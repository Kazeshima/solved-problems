import Separation.Code
import Separation.Continuants
import Singleton.Period

/-!
# Recovering words from matrices

The first column determines the first letter. Multiplication by its
adjugate removes it and reduces the problem to the tails.
-/

namespace Hughes.Separation
variable {α : Type} [DecidableEq α] {s u v : List α}

def encode (s : List α) : List α → M
  | [] => 1
  | a::w => M.letter (code s a) * encode s w

@[simp] theorem encode_nil (s : List α) : encode s [] = 1 := rfl

theorem encode_append (s u v : List α) : encode s (u++v) = encode s u * encode s v := by
  induction u with
  | nil => simp
  | cons a u ih => rw [List.cons_append,encode,encode,ih,M.assoc]

theorem encode_power (s T : List α) (n : Nat) :
    encode s (copies T n) = M.power (encode s T) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [copies,encode_append,ih,M.power]

theorem encode_det (s u : List α) : (encode s u).det=1 := by
  induction u with
  | nil => rfl
  | cons a u ih => rw [encode,M.det_mul,M.letter_det,ih,mul_one]

theorem encode_good (s u : List α) : (encode s u).Good := by
  induction u with
  | nil => exact M.Good.unit
  | cons a u ih => exact ih.mul (code_positive s a)

theorem encode_large (s : List α) (h : 0 < u.length) : 2 < (encode s u).tr := by
  cases u with
  | nil => simp at h
  | cons a u => exact (encode_good s u).large (code_positive s a)

theorem encode_inj (hu : ∀ a ∈ u, a ∈ s) (hv : ∀ a ∈ v, a ∈ s)
    (he : encode s u=encode s v) : u=v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons a v =>
      have h := encode_large s (u:=a::v) (by simp)
      rw [←he,encode_nil] at h
      simp [M.tr] at h
  | cons a u ih =>
    cases v with
    | nil =>
      have h := encode_large s (u:=a::u) (by simp)
      rw [he,encode_nil] at h
      simp [M.tr] at h
    | cons b v =>
      rw [encode,encode] at he
      obtain rfl := code_inj (hu a (by simp)) (hv b (by simp))
        ((encode_good s u).recover (encode_good s v) he)
      exact congrArg (List.cons a) (ih (fun t ht => hu t (by simp [ht]))
        (fun t ht => hv t (by simp [ht])) (M.cancel (M.letter_det _) he))

end Hughes.Separation
