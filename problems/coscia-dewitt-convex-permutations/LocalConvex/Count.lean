import LocalConvex.Insert

/-! Exact finite enumeration with three upper bounds. -/
namespace LocalConvex
open List
open scoped Classical
noncomputable section

/-- An upper bound, possibly absent. -/
inductive Cap where
  | free
  | bound (m : ℕ)

namespace Cap

def pass : Cap → ℕ → Prop
  | free, _ => True
  | bound h, n => n ≤ h

def up : Cap → Cap
  | free => free
  | bound h => bound (h+1)

def down : Cap → Cap
  | free => free
  | bound h => bound (h-1)

@[simp] theorem pass_zero (u : Cap) : u.pass 0 := by cases u <;> simp [pass]
@[simp] theorem pass_pred (u : Cap) (a : ℕ) : u.pass (a-1) ↔ u.up.pass a := by
  cases u <;> simp [pass,up]

theorem pass_succ {t : Cap} (h : t.pass 1) (a : ℕ) : t.pass (a+1) ↔ t.down.pass a := by
  cases t <;> simp [pass,down] at *
  omega

end Cap
open Cap

/-- Oriented permutations on `[0,n]`. We use the enumeration only for
`n ≥ 1`, so the least entry belongs to a unique end. -/
def oriented (k n : ℕ) (t u v : Cap) : Finset (List ℕ) :=
  (permutations k (n+1)).filter (fun p =>
    Start p ∧ t.pass (S p) ∧ u.pass (D p) ∧ v.pass (E p))

def cards (k n : ℕ) (t u v : Cap) := (oriented k n t u v).card

variable {k n : ℕ} {t u v : Cap} {p q : List ℕ}

theorem mem_oriented : p ∈ oriented k n t u v ↔
    IsPerm k (n+1) p ∧ Start p ∧ t.pass (S p) ∧ u.pass (D p) ∧ v.pass (E p) := by
  rw [oriented, Finset.mem_filter, mem_permutations]

theorem cards_both (hk : k ≤ 2) (n : ℕ) :
    count k (n+2) = 2 * cards k (n+1) free free free := by
  let L := oriented k (n+1) free free free
  have hc : ∀ p, p ∈ L ↔ IsPerm k (n+2) p ∧ Start p := by
    intro p
    simp [L, mem_oriented,pass]
  have hu : permutations k (n+2) = L ∪ L.image reverse := by
    ext p
    rw [mem_permutations, Finset.mem_union, Finset.mem_image,hc]
    constructor
    · intro h
      rcases ends hk h with h₁ | h₂
      · exact .inl ⟨h,h₁⟩
      · exact .inr ⟨_,(hc _).mpr ⟨h.rev,h₂⟩,reverse_reverse _⟩
    · rintro (⟨h,_⟩ | ⟨q,hq,rfl⟩)
      · exact h
      · exact ((hc _).mp hq).1.rev
  have hd : Disjoint L (L.image reverse) := by
    rw [Finset.disjoint_left]
    intro p h₁ h₂
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h₂
    obtain ⟨h,e⟩ := (hc _).mp hq
    exact ends_exclusive h e ((hc _).mp h₁).2
  rw [count,hu,Finset.card_union_of_disjoint hd,
      Finset.card_image_of_injective _ (fun x y h => by simpa using congrArg List.reverse h),
      Nat.two_mul]
  rfl

theorem cards_start (k : ℕ) (t u v : Cap) (ht : t.pass 1) :
    cards k 1 t u v = 1 := by
  have he : oriented k 1 t u v = {[0,1]} := by
    ext p
    rw [mem_oriented,Finset.mem_singleton]
    constructor
    · rintro ⟨h,e,_⟩
      obtain ⟨q,hq,rfl⟩ := peel h e
      have hp := hq.1
      have : q = [0] := by
        have hl := hq.length
        have hz : 0 ∈ q := hp.mem_iff.mpr (by simp)
        match q with
        | [] => simp at hl
        | [i] => simp at hz; simp [hz]
        | _ :: _ :: _ => simp at hl
      rw [this]
      rfl
    · rintro rfl
      exact ⟨⟨Perm.refl _,good_short (by decide)⟩,⟨_,rfl⟩,ht,pass_zero u,pass_zero v⟩
  rw [cards,he,Finset.card_singleton]

theorem cards_zero (k n : ℕ) (u v : Cap) : cards k (n+1) (bound 0) u v = 0 := by
  rw [cards, Finset.card_eq_zero, Finset.eq_empty_iff_forall_not_mem]
  intro p h
  obtain ⟨hp,hs,ht,_⟩ := mem_oriented.mp h
  apply ends_exclusive hp hs
  change front p.reverse ≤ 0 at ht
  have hl := hp.length
  have hl' : p.reverse.length = n+2 := by simpa
  cases eq : p.reverse with
  | nil => simp [eq] at hl'
  | cons a r =>
    simp [eq,front] at ht
    subst a
    exact ⟨r,rfl⟩

end
end LocalConvex
