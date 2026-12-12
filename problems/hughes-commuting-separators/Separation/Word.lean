import Separation.Trace
import Separation.Encode

/-!
# Two powers between the same two inserted blocks

The exterior contexts may differ completely, and the one-slot
representation may start in either context. The trace discards both
contexts without any assumption about the cut.
-/

namespace Hughes.Separation
variable {α : Type} {x y u v w T L R A B : List α} {i j : Nat}

theorem M.strip {L R : M} (hL : L.det=1) (hR : R.det=1) (X Y : M) :
    M.tr ((L*X*R)*(L*Y*R).adj) = M.tr (X*Y.adj) := by
  rw [M.adj_mul,M.adj_mul,←M.assoc,M.assoc (L*X),M.adj_right hR,M.mul_unit,
    ←M.assoc,M.assoc L,M.tr_conj hL]

section
variable [DecidableEq α]

theorem one_trace (s : List α) (h : Insert 1 u v w) :
    (encode s w * (encode s v).adj).tr = (encode s u).tr := by
  obtain ⟨l,r,rfl,rfl⟩ := as_one h
  rw [encode_append,encode_append,encode_append]
  have hs := M.strip (encode_det s l) (encode_det s r) (encode s u) 1
  have ha : M.adj 1=1 := by apply M.ext <;> simp [M.adj]
  simpa only [M.mul_unit,ha] using hs

theorem middle_trace (s : List α)
    (h : Insert 1 (x++y) (L++T++R) (L++(x++T++y)++R)) :
    (encode s x * encode s T * encode s y * (encode s T).adj).tr =
      (encode s x * encode s y).tr := by
  have hh := one_trace s h
  simp only [encode_append] at hh
  rwa [M.strip (encode_det s L) (encode_det s R)] at hh

end

theorem two_powers (ht : 0 < T.length) (hi : 0<i) (hj : 0<j)
    (h₁ : Insert 1 (x++y) (L++copies T i++R) (L++(x++copies T i++y)++R))
    (h₂ : Insert 1 (x++y) (A++copies T (i+j)++B) (A++(x++copies T (i+j)++y)++B)) :
    x++T=T++x ∨ y++T=T++y := by
  classical
  let s := x++y++T
  have he := middle_trace s h₁
  have he' := middle_trace s h₂
  rw [encode_power] at he he'
  rcases M.trace_rigid (encode_det s T) (encode_large s ht) hi hj he he' with h|h
  · left
    rw [←encode_append,←encode_append] at h
    apply encode_inj _ _ h
    · intro a ha; rcases List.mem_append.mp ha with ha|ha <;> simp [s,ha]
    · intro a ha; rcases List.mem_append.mp ha with ha|ha <;> simp [s,ha]
  · right
    rw [←encode_append,←encode_append] at h
    apply encode_inj _ _ h
    · intro a ha; rcases List.mem_append.mp ha with ha|ha <;> simp [s,ha]
    · intro a ha; rcases List.mem_append.mp ha with ha|ha <;> simp [s,ha]

end Hughes.Separation
