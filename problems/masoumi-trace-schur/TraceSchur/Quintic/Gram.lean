import TraceSchur.Basic

/-! # Exact Gram checks for the degree-five certificate

The checker uses 36 coordinates for the words of length two. A certificate
for a matrix Q gives a positive common multiplier and an integer weighted
sum of rank-one matrices. All comparisons are equality of integers.
-/

open Matrix
open scoped Matrix ComplexOrder

namespace TraceSchur.Quintic

/-- A list sum with an explicit index list, also used to interpret word sums. -/
def total {α β : Type*} [AddMonoid β] (l : List α) (f : α → β) : β :=
  (l.map f).sum

section
variable {α β : Type*}

@[simp] theorem total_nil [AddMonoid β] (f : α → β) : total [] f = 0 := rfl
@[simp] theorem total_cons [AddMonoid β] (a : α) (l : List α) (f : α → β) :
    total (a :: l) f = f a + total l f := by simp [total]

theorem total_congr [AddMonoid β] {l : List α} {f g : α → β}
    (h : ∀ i ∈ l, f i = g i) : total l f = total l g := by
  unfold total
  rw [List.map_congr_left h]

theorem total_add [AddCommMonoid β] (l : List α) (f g : α → β) :
    total l (fun i => f i + g i) = total l f + total l g := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [total_cons, ih]; abel

theorem total_mul (l : List α) (c : ℝ) (f : α → ℝ) :
    total l (fun i => c * f i) = c * total l f := by
  induction l <;> simp_all [mul_add]

theorem total_zero (l : List α) : total l (fun _ => (0 : ℝ)) = 0 := by
  induction l <;> simp_all

end

abbrev Grid := ℕ → ℕ → ℤ
abbrev VectorZ := ℕ → ℤ
abbrev Squares := List (ℕ × VectorZ)
def coords : List ℕ := List.range 36
def asVector (r : List ℤ) : VectorZ := fun i => r[i]?.getD 0
def asGrid (m : List (List ℤ)) : Grid := fun i => asVector (m[i]?.getD [])

def outerSum (s : Squares) (i j : ℕ) : ℤ :=
  total s (fun r => (r.1 : ℤ) * r.2 i * r.2 j)

def checkGram (q : Grid) (d : ℕ) (s : Squares) : Bool :=
  0 < d && coords.all (fun i => coords.all (fun j =>
    decide ((d : ℤ) * q i j = outerSum s i j)))

noncomputable section

def form (q : Grid) (f : ℕ → ℕ → ℝ) : ℝ :=
  total coords fun i => total coords fun j => (q i j : ℝ) * f i j

theorem form_add (q : Grid) (f g : ℕ → ℕ → ℝ) :
    form q (fun i j => f i j + g i j) = form q f + form q g := by
  simp only [form, mul_add, total_add]

theorem form_mul (q : Grid) (c : ℝ) (f : ℕ → ℕ → ℝ) :
    form q (fun i j => c * f i j) = c * form q f := by
  simp only [form, mul_left_comm _ c, total_mul]

private theorem form_outer (s : Squares) (f : ℕ → ℕ → ℝ)
    (h : ∀ r : VectorZ, 0 ≤ form (fun i j => r i * r j) f) :
    0 ≤ form (outerSum s) f := by
  induction s with
  | nil =>
    simp only [form, outerSum, total_nil, Int.cast_zero, zero_mul, total_zero, le_refl]
  | cons r s ih =>
    have e : form (outerSum (r :: s)) f = r.1 * form (fun i j => r.2 i * r.2 j) f +
        form (outerSum s) f := by
      unfold form
      have step (i j : ℕ) :
          (outerSum (r :: s) i j : ℝ) * f i j =
            r.1 * (((r.2 i * r.2 j : ℤ) : ℝ) * f i j) +
              (outerSum s i j : ℝ) * f i j := by
        simp only [outerSum, total_cons, Int.cast_add, Int.cast_mul, Int.cast_natCast]
        ring
      simp only [step, total_add, total_mul]
    rw [e]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (h _)) ih

variable {ι : Type*} [Fintype ι]

def pair (W A B : Mat ι) := tr (W * (Aᴴ * B))

private theorem pair_smul (W A B : Mat ι) (m n : ℤ) :
    pair W (m • A) (n • B) = (m : ℝ) * n * pair W A B := by
  simp only [pair, tr, conjTranspose_smul, star_trivial, smul_mul_assoc, mul_smul_comm,
    trace_smul, Complex.re_zsmul]
  simp only [zsmul_eq_mul, mul_assoc]
  ring

private theorem pair_left (W B : Mat ι) (f : ℕ → Mat ι) (l : List ℕ) :
    pair W (total l f) B = total l (fun i => pair W (f i) B) := by
  induction l with
  | nil => simp [pair, tr]
  | cons i l ih =>
    rw [total_cons, total_cons, ← ih]
    simp only [pair, conjTranspose_add, add_mul, mul_add, tr_add]

private theorem pair_right (W A : Mat ι) (f : ℕ → Mat ι) (l : List ℕ) :
    pair W A (total l f) = total l (fun i => pair W A (f i)) := by
  induction l with
  | nil => simp [pair, tr]
  | cons i l ih =>
    rw [total_cons, total_cons, ← ih]
    simp only [pair, mul_add, tr_add]

private theorem pair_nonneg [DecidableEq ι] {W : Mat ι} (hw : W.PosSemidef)
    (Z : ℕ → Mat ι) (r : VectorZ) :
    0 ≤ form (fun i j => r i * r j) (fun i j => pair W (Z i) (Z j)) := by
  let X := total coords (fun i => r i • Z i)
  have h := tr_weighted hw Xᴴ
  rw [conjTranspose_conjTranspose] at h
  change 0 ≤ pair W X X at h
  unfold X at h
  rw [pair_left] at h
  simp only [pair_right, pair_smul] at h
  simpa only [form, Int.cast_mul] using h

/-- A successful integer check implies positivity in every matrix size. -/
theorem gram_sound [DecidableEq ι] {q : Grid} {d : ℕ} {s : Squares}
    (ok : checkGram q d s = true) {W : Mat ι} (hw : W.PosSemidef)
    (Z : ℕ → Mat ι) : 0 ≤ form q (fun i j => pair W (Z i) (Z j)) := by
  simp only [checkGram, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  let f := fun i j => pair W (Z i) (Z j)
  have e : form (outerSum s) f = (d : ℝ) * form q f := by
    unfold form
    rw [← total_mul]
    refine total_congr fun i hi => ?_
    rw [← total_mul]
    refine total_congr fun j hj => ?_
    rw [← ok.2 i hi j hj, Int.cast_mul, Int.cast_natCast, mul_assoc]
  have h := form_outer s f (pair_nonneg hw Z)
  rw [e] at h
  exact nonneg_of_mul_nonneg_right h (by exact_mod_cast ok.1 : (0 : ℝ) < d)

end
end TraceSchur.Quintic
