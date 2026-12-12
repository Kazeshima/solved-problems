import Transversal.Moments

/-! Exact obstruction for the five canonical primitive vectors at order 120.
The list of candidate vectors itself comes from the sign-matrix enumeration.
-/

open Finset
noncomputable section

namespace Transversal
namespace Fibres

/-- Subset sums in coordinate order, reduced modulo 120. -/
def residue : (a : List ℕ) → Word a.length → ℕ
  | [], _ => 0
  | b::t, x => if x (0 : Fin (t.length+1)) then (residue t (Fin.tail x) + b) % 120 else residue t (Fin.tail x)

/-- One entry for each basis word, including multiplicities. -/
def residues : List ℕ → List ℕ
  | [] => [0]
  | b::t => let v := residues t; (v.map (fun x => (x+b) % 120)) ++ v

theorem residue_lt (a : List ℕ) (x : Word a.length) : residue a x < 120 := by
  induction a with
  | nil => simp [residue]
  | cons b t ih =>
    rw [residue]
    split
    · exact Nat.mod_lt _ (by decide)
    · apply ih

theorem sum_residues (a : List ℕ) (f : ℕ → ℕ) :
    ∑ x : Word a.length, f (residue a x) = ((residues a).map f).sum := by
  induction a generalizing f with
  | nil => simp [residue, residues, Word]
  | cons b t ih =>
    let e : (Bool × Word t.length) ≃ Word (b::t).length :=
      Fin.consEquiv (fun _ : Fin (t.length+1) => Bool)
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool]
    have et : ∀ (q : Bool) (x : Word t.length), Fin.tail (e (q,x)) = x := by
      intro q x
      funext i
      simp [Fin.tail,e]
    have ez : ∀ (q : Bool) (x : Word t.length), e (q,x) (0 : Fin (t.length+1)) = q := by
      intro q x
      simp [e]
    simp only [residues, List.map_append, List.map_map, List.sum_append,
      residue, et, ez, if_true, Bool.false_eq_true, if_false]
    exact congrArg₂ (· + ·) (ih (fun u => f ((u+b)%120))) (ih f)

theorem fibre_card (a : List ℕ) (r : ℕ) :
    (univ.filter (fun x : Word a.length => residue a x = r)).card = (residues a).count r := by
  rw [card_filter]
  refine Eq.trans (sum_residues a (fun x => if x = r then 1 else 0)) ?_
  generalize residues a = xs
  induction xs with
  | nil => rfl
  | cons b t ih =>
    simp only [List.map_cons, List.sum_cons, List.count_cons, beq_iff_eq, ih]
    exact Nat.add_comm _ _

def classes : List (List ℕ × ℕ × ℕ) :=
  [([3,4,16,18,25,27,42,44,55],15,15),
   ([3,4,16,18,25,27,42,44,56],24,0),
   ([3,4,16,18,25,27,42,55,56],30,30),
   ([3,4,16,18,25,27,44,55,56],20,20),
   ([3,4,16,18,25,42,44,55,56],40,40)]

/- To avoid scanning 512 words separately for each residue in the kernel,
encode the histogram in base 1024. No digit can overflow. -/
def pack (xs : List ℕ) : ℕ := (xs.map (fun x => 1024^x)).sum

def low (r : ℕ) (xs : List ℕ) : ℕ :=
  (xs.map (fun x => if x ≤ r then 1024^x else 0)).sum

theorem packed_low (r : ℕ) (xs : List ℕ) :
    pack xs ≡ low r xs [MOD 1024^(r+1)] := by
  induction xs with
  | nil => exact Nat.ModEq.refl _
  | cons x t ih =>
    simp only [pack, low, List.map_cons,List.sum_cons]
    refine Nat.ModEq.add ?_ ih
    split
    · exact Nat.ModEq.refl _
    · exact Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow _ (by omega))

theorem low_bounds (r : ℕ) (xs : List ℕ) :
    xs.count r * 1024^r ≤ low r xs ∧ low r xs ≤ xs.length * 1024^r := by
  induction xs with
  | nil => simp [low]
  | cons x t ih =>
    have u : (if x ≤ r then 1024^x else 0) ≤ (1024:ℕ)^r := by
      split
      · exact Nat.pow_le_pow_right (by decide) (by assumption)
      · exact Nat.zero_le _
    simp only [low, List.map_cons, List.sum_cons, List.count_cons, beq_iff_eq,
      List.length_cons, add_mul, one_mul]
    unfold low at ih
    by_cases h : x = r
    · subst x
      simp only [if_true, le_refl, one_mul]
      omega
    · simp only [if_neg h,zero_mul]
      omega

theorem count_bound (r : ℕ) (xs : List ℕ) (h : xs.length < 1024) :
    xs.count r * 1024^r ≤ pack xs % 1024^(r+1) := by
  obtain ⟨hl,hu⟩ := low_bounds r xs
  have hb : low r xs < 1024^(r+1) := by
    rw [pow_succ']
    exact hu.trans_lt (Nat.mul_lt_mul_of_pos_right h (by positivity))
  rw [(show pack xs % 1024^(r+1) = low r xs % 1024^(r+1) from packed_low r xs),
      Nat.mod_eq_of_lt hb]
  exact hl

def Test (a : List ℕ) (k b : ℕ) : Prop :=
  a.length = 9 ∧ 0 < k ∧ k < 120 ∧ (residues a).length < 1024 ∧
  ∀ r : Fin 120, 10 * 1024^r.val ≤ pack (residues a) % 1024^(r.val+1) →
    r.val * k % 120 = b

instance testDecidable (a : List ℕ) (k b : ℕ) : Decidable (Test a k b) := by
  unfold Test
  infer_instance

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem classes_checked (a : List ℕ) (k b : ℕ) (h : (a,k,b) ∈ classes) : Test a k b := by
  simp only [classes,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩)
    <;> decide +kernel

/-- The histogram obstruction is invariant under relabelling the words. -/
theorem power_on_image {a : List ℕ} {k b : ℕ} (ht : Test a k b)
    {ζ μ : ℂ} (hz : IsPrimitiveRoot ζ 120)
    {n : ℕ} (e : Word n ≃ Word a.length) {u : State n} (high : 10 ≤ (supp u).card)
    (eig : ∀ x ∈ supp u, ζ ^ residue a (e x) = μ) : μ ^ k = ζ ^ b := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (supp u).card by omega)
  let r : Fin 120 := ⟨residue a (e x), residue_lt a (e x)⟩
  have hsub : (supp u).image e ⊆ univ.filter (fun y => residue a y = r.val) := by
    intro y hy
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hy
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    exact hz.pow_inj (residue_lt _ (e w)) (residue_lt _ (e x))
      ((eig w hw).trans (eig x hx).symm)
  have hc := Finset.card_le_card hsub
  rw [card_image_of_injective _ e.injective, fibre_card] at hc
  have hb := count_bound r.val (residues a) ht.2.2.2.1
  have eq := ht.2.2.2.2 r ((Nat.mul_le_mul_right _ (by omega : 10 ≤ _)).trans hb)
  change residue a (e x) * k % 120 = b at eq
  rw [← eig x hx, ← pow_mul, ← eq, hz.eq_orderOf, pow_mod_orderOf]

/-- Every eigenvalue on a full-dimensional support has the same k-th power. -/
theorem power {a : List ℕ} {k b : ℕ} (ht : Test a k b)
    {ζ μ : ℂ} (hz : IsPrimitiveRoot ζ 120)
    {u : State a.length} (hu : Full u)
    (eig : ∀ x ∈ supp u, ζ ^ residue a x = μ) : μ ^ k = ζ ^ b := by
  have h := hu.card
  have len := ht.1
  exact power_on_image ht hz (Equiv.refl _) (by omega : 10 ≤ (supp u).card) eig

/-- Terminal kernel check. A code in one of these five sectors cannot have
projective order 120. Only one support needs an affine-rank hypothesis. -/
theorem smaller_power {a : List ℕ} {k b : ℕ} (hc : (a,k,b) ∈ classes)
    {ζ μ ν : ℂ} (hz : IsPrimitiveRoot ζ 120)
    {u v : State a.length} (h : Code u v) (hu : Full u)
    (eu : ∀ x ∈ supp u, ζ ^ residue a x = μ)
    (ev : ∀ x ∈ supp v, ζ ^ residue a x = ν) :
    0 < k ∧ k < 120 ∧ μ ^ k = ν ^ k := by
  have ht := classes_checked a k b hc
  have hn : 0 < a.length := by rw [ht.1]; decide
  have hv := (full_iff hn h).mp hu
  exact ⟨ht.2.1,ht.2.2.1,(power ht hz hu eu).trans (power ht hz hv ev).symm⟩

end Fibres
end Transversal
