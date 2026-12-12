import Separation.Matrix

/-!
# An injective matrix encoding of a finite set of letters

The alphabet may be infinite. Codes need only distinguish the finitely
many letters occurring in the words under consideration.
-/

namespace Hughes.Separation
variable {α : Type} {x y : α} {s u v : List α}

section
variable [DecidableEq α]

def code : List α → α → Int
  | [], _ => 1
  | a::w, b => if b=a then 1 else code w b + 1

theorem code_positive (s : List α) (x : α) : 0 < code s x := by
  induction s with
  | nil => simp [code]
  | cons a w ih => rw [code]; split <;> omega

theorem code_inj (hx : x ∈ s) (hy : y ∈ s) (he : code s x = code s y) : x=y := by
  induction s with
  | nil => simp at hx
  | cons a w ih =>
    rw [code,code] at he
    have := code_positive w x
    have := code_positive w y
    by_cases h : x=a <;> by_cases k : y=a
    · exact h.trans k.symm
    · rw [if_pos h,if_neg k] at he
      omega
    · rw [if_neg h,if_pos k] at he
      omega
    · rw [if_neg h,if_neg k] at he
      exact ih ((List.mem_cons.mp hx).resolve_left h) ((List.mem_cons.mp hy).resolve_left k)
        (by omega)

end

namespace M
variable {k j : Int} {X Y : M}

def letter (n : Int) : M := ⟨n+1,n,1,1⟩

theorem letter_det (n : Int) : (letter n).det=1 := by simp [letter,det]

def Good (X : M) : Prop := 0 < X.a ∧ 0 ≤ X.b ∧ 0 ≤ X.c ∧ 0 < X.d

theorem Good.unit : Good 1 := by simp [Good]

theorem Good.mul (h : Good X) (hk : 0 < k) : Good (letter k*X) := by
  obtain ⟨ha,hb,hc,hd⟩ := h
  have := Int.mul_pos (by omega : 0<k+1) ha
  have := Int.mul_nonneg (by omega : 0≤k) hc
  have := Int.mul_nonneg (by omega : 0≤k+1) hb
  have := Int.mul_pos hk hd
  simp [Good,letter]
  omega

theorem Good.large (h : Good X) (hk : 0 < k) : 2 < (letter k*X).tr := by
  obtain ⟨ha,hb,hc,hd⟩ := h
  have := Int.mul_le_mul_of_nonneg_right (by omega : 2≤k+1) (by omega : 0≤X.a)
  have := Int.mul_nonneg (by omega : 0≤k) hc
  simp [letter,tr]
  omega

theorem Good.interval (h : Good X) (k : Int) :
    0 < (letter k*X).c ∧ k*(letter k*X).c < (letter k*X).a ∧
      (letter k*X).a ≤ (k+1)*(letter k*X).c := by
  obtain ⟨ha,_,hc,_⟩ := h
  simp [letter,Int.add_mul,Int.mul_add]
  omega

theorem Good.recover (h : Good X) (h' : Good Y) (he : letter k*X=letter j*Y) : k=j := by
  obtain ⟨hc,hl,hr⟩ := h.interval k
  obtain ⟨_,hl',hr'⟩ := h'.interval j
  rw [←he] at hl' hr'
  by_cases hk : k=j
  · exact hk
  by_cases h₀ : k<j
  · have := Int.mul_le_mul_of_nonneg_right (by omega : k+1≤j)
      (by omega : 0≤(letter k*X).c)
    omega
  · have := Int.mul_le_mul_of_nonneg_right (by omega : j+1≤k)
      (by omega : 0≤(letter k*X).c)
    omega

end M
end Hughes.Separation
