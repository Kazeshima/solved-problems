import Ising.Lift

/-!
The sign-free part of the proof. A marked function is a positive linear
combination of monomials in disagreements. They may take either sign
before summation. The exact support ensures that all boundary bonds
are evaluated at their constant weights.
-/
noncomputable section
namespace Ising.Data
open Finset

variable {V A : Type*} (G : Data V A)

def spans (D : Finset A) (L : List V) : Prop :=
  ∀ x, x ∈ L ↔ ∃ a ∈ D, G.incident a x

inductive Marked (D : Finset A) : Func V → Prop
  | zero : Marked D 0
  | atom (L : List V) (h : G.spans D L) (r : ℝ) (hr : 0 ≤ r) :
      Marked D (fun ρ => c r * monomial L ρ)
  | add {f g} : Marked D f → Marked D g → Marked D (f+g)

variable {G} {D F : Finset A} {f g : Func V}

theorem Marked.scale (hf : G.Marked D f) {r : ℝ} (h : 0 ≤ r) :
    G.Marked D (fun ρ => c r * f ρ) := by
  induction hf with
  | zero => simpa using (Marked.zero (G:=G) (D:=D))
  | atom L hl d hd =>
    simpa only [map_mul,mul_assoc] using Marked.atom L hl (r*d) (mul_nonneg h hd)
  | add _ _ h1 h2 =>
    convert h1.add h2 using 1
    funext; simp only [Pi.add_apply, mul_add]

theorem Marked.mul [DecidableEq A] (hf : G.Marked D f) (hg : G.Marked F g) :
    G.Marked (D ∪ F) (f*g) := by
  induction hf with
  | zero => rw [zero_mul]; exact .zero
  | add _ _ h1 h2 => rw [add_mul]; exact h1.add h2
  | atom L hl d hd =>
    induction hg with
    | zero => rw [mul_zero]; exact .zero
    | add _ _ h1 h2 => rw [mul_add]; exact h1.add h2
    | atom T ht b hb =>
      have hs : G.spans (D ∪ F) (L++T) := by
        intro x
        rw [List.mem_append,hl,ht]
        simp only [mem_union]
        constructor
        · rintro (⟨a,ha,hx⟩|⟨a,ha,hx⟩)
          · exact ⟨a,Or.inl ha,hx⟩
          · exact ⟨a,Or.inr ha,hx⟩
        · rintro ⟨a,ha|ha,hx⟩
          · exact Or.inl ⟨a,ha,hx⟩
          · exact Or.inr ⟨a,ha,hx⟩
      convert Marked.atom _ hs (d*b) (mul_nonneg hd hb) using 1
      funext ρ
      simp only [Pi.mul_apply,monomial_append,map_mul]
      ring

theorem Marked.vanish {x : V} (hf : G.Marked D f) (hx : ∃ a ∈ D, G.incident a x)
    (ρ : Pairing V) (he : ρ (x,true) = ρ (x,false)) : f ρ = 0 := by
  induction hf with
  | zero => rfl
  | atom L hl d hd =>
    have h := marks_consistent ((hl x).mpr hx) (side true ρ) (side false ρ) he
    change c d * marks L (side true ρ) (side false ρ) = 0
    rw [h,mul_zero]
  | add _ _ h1 h2 => rw [Pi.add_apply,h1,h2,zero_add]

theorem Marked.halve (hf : G.Marked D f) (hg : G.Marked D g) {v : Func V}
    (h : ∀ ρ, f ρ + g ρ = 2 * v ρ) : G.Marked D v := by
  convert (hf.add hg).scale (by norm_num : (0:ℝ) ≤ 1/2) using 1
  funext ρ
  rw [Pi.add_apply, h, ← mul_assoc, half_twice, one_mul]

variable (G)
def even (a : A) : Func V :=
  fun ρ => c ((1-G.b a)^2 / 2) *
    monomial [G.left a,G.left a,G.right a,G.right a] ρ

def odd (a : A) : Func V :=
  fun ρ => c ((1-G.b a^2) / 2) * monomial [G.left a,G.right a] ρ

def active (t : A → Bool) (a : A) : Func V :=
  if t a then G.even a - G.odd a else G.even a + G.odd a

def neutral (a : A) : Func V :=
  G.bond (fun _ => false) a - G.active (fun _ => false) a

theorem marked_even (a : A) : G.Marked {a} (G.even a) := by
  apply Marked.atom
  · intro x; simp [incident,eq_comm]
  · positivity
theorem marked_odd (a : A) : G.Marked {a} (G.odd a) := by
  apply Marked.atom
  · intro x; simp [incident,eq_comm]
  · exact div_nonneg (by nlinarith [G.pos a,G.le a]) (by norm_num)

theorem marked_active (t : A → Bool) (a : A) :
    G.Marked {a} (G.active (fun _ => false) a + G.active t a) ∧
    G.Marked {a} (G.active (fun _ => false) a - G.active t a) := by
  have he := G.marked_even a
  have ho := G.marked_odd a
  simp only [active,Bool.false_eq_true,↓reduceIte]
  split
  · constructor
    · convert he.add he using 1; ring
    · convert ho.add ho using 1; ring
  · rw [sub_self]
    exact ⟨(he.add ho).add (he.add ho),.zero⟩

variable [DecidableEq A]

theorem marked_product (t : A → Bool) (F : Finset A) :
    G.Marked F ((∏ a ∈ F, G.active (fun _ => false) a) + ∏ a ∈ F, G.active t a) ∧
    G.Marked F ((∏ a ∈ F, G.active (fun _ => false) a) - ∏ a ∈ F, G.active t a) := by
  induction F using Finset.induction_on with
  | empty =>
    rw [prod_empty,prod_empty,sub_self]
    have h : G.Marked ∅ 1 := by
      convert Marked.atom [] (G:=G) (D:=∅) (by simp [spans]) 1 zero_le_one using 1
      funext; simp [monomial]
    exact ⟨h.add h,.zero⟩
  | @insert a F ha ih =>
    rw [prod_insert ha,prod_insert ha]
    have h := G.marked_active t a
    have hu : {a} ∪ F = insert a F := by ext; simp
    constructor
    · have h₁ := h.1.mul ih.1
      have h₂ := h.2.mul ih.2
      rw [hu] at h₁ h₂
      exact h₁.halve h₂ fun ρ => by simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply]; ring
    · have h₁ := h.1.mul ih.2
      have h₂ := h.2.mul ih.1
      rw [hu] at h₁ h₂
      exact h₁.halve h₂ fun ρ => by simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply]; ring

def defect (t : A → Bool) (D : Finset A) : Func V :=
  G.contact.correction (G.active (fun _ => false)) (G.active t) D

theorem marked_defect (t : A → Bool) (D : Finset A) : G.Marked D (G.defect t D) := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    unfold defect at *
    by_cases h0 : D = ∅
    · subst D
      rw [Contact.correction_empty]
      convert Marked.atom [] (G:=G) (D:=∅) (by simp [spans]) 1 zero_le_one using 1
      funext; simp [monomial]
    by_cases h : ∀ S ∈ G.contact.pieces D, S = ∅ ∨ S = D
    · rw [G.contact.correction_connected _ _ D h0 h]
      exact (G.marked_product t D).2
    push_neg at h
    obtain ⟨S,hs,h1,h2⟩ := h
    obtain ⟨sub,ap⟩ := Contact.mem_pieces.mp hs
    have hS := Finset.ssubset_iff_subset_ne.mpr ⟨sub,h2⟩
    have hT : D \ S ⊂ D := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset,fun he => ?_⟩
      obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr h1
      have hh : a ∈ D \ S := he.symm ▸ sub ha
      exact (mem_sdiff.mp hh).2 ha
    have hh := (ih _ hS).mul (ih _ hT)
    rw [← Contact.correction_mul _ _ _ ap, union_sdiff_of_subset sub] at hh
    exact hh
end Ising.Data
