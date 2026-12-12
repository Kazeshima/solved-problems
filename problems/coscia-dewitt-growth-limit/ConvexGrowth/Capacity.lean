import ConvexGrowth.Replicate

/-! A finite record specifies the periods and cardinalities of its
allowed block families. Cartesian products give an upper capacity, even
when some combinations of blocks cannot occur together. -/
namespace ConvexGrowth
open ConvexPatterns List

structure Block where
  period : ℕ
  choices : ℕ

def size (L : List Block) : ℕ := (L.map Block.period).sum
def choices (L : List Block) : ℕ := (L.map Block.choices).prod

def Fits (A : Block → Prop) (r n : ℕ) (L : List Block) :=
  (∀ a ∈ L, A a) ∧ size L * r ≤ n*(r+1)

/-- At most n/r extra bits, with at most n/r excess total period.
The last inequality states the count obtained from injective recovery. -/
def FiniteCode (A : Block → Prop) (k r n : ℕ) :=
  ∃ records : List (List Block), records.length^r ≤ 2^n ∧
    (∀ L ∈ records, Fits A r n L) ∧
    LocalConvex.count k n ≤ (records.map choices).sum

variable {A : Block → Prop} {x : ℝ} {k r n : ℕ} {L : List Block}

theorem choices_le (hx : 1 ≤ x) (hb : ∀ a, A a → (a.choices:ℝ) ≤ x^a.period)
    (h : ∀ a ∈ L, A a) :
    (choices L : ℝ) ≤ x ^ size L := by
  induction L with
  | nil => simp [choices,size]
  | cons a t ih =>
    have ha := hb a (h a (by simp))
    have hh := ih (fun b hb => h b (by simp [hb]))
    simp only [choices,size,map_cons,prod_cons,sum_cons,Nat.cast_mul,pow_add]
    exact mul_le_mul ha hh (by positivity) (pow_nonneg (by linarith) _)

theorem Fits.bound (hx : 1 ≤ x) (hb : ∀ a, A a → (a.choices:ℝ) ≤ x^a.period)
    (hs : Fits A r n L) :
    (choices L : ℝ)^r ≤ x ^ (n*(r+1)) := by
  apply le_trans (pow_le_pow_left₀ (by positivity) (choices_le hx hb hs.1) r)
  rw [← pow_mul]
  exact pow_le_pow_right₀ hx hs.2

theorem finite_peak (records : List (List Block)) (h : ∀ L ∈ records, Fits A r n L) :
    ∃ C : ℕ, (records.map choices).sum ≤ records.length*C ∧
      (C=0 ∨ ∃ L, Fits A r n L ∧ choices L = C) := by
  induction records with
  | nil => exact ⟨0,by simp,.inl rfl⟩
  | cons L t ih =>
    obtain ⟨C,hC,hr⟩ := ih (fun p hp => h p (by simp [hp]))
    refine ⟨max (choices L) C,?_,?_⟩
    · simp only [map_cons,sum_cons,length_cons,Nat.add_mul,Nat.one_mul]
      rw [Nat.add_comm (choices L)]
      exact Nat.add_le_add (le_trans hC (Nat.mul_le_mul_left _ (le_max_right _ _)))
        (le_max_left _ _)
    · rcases le_total (choices L) C with he | he
      · rwa [max_eq_right he]
      · rw [max_eq_left he]
        exact .inr ⟨L,h L (by simp),rfl⟩

theorem FiniteCode.bound (hx : 1 ≤ x) (hb : ∀ a, A a → (a.choices:ℝ) ≤ x^a.period)
    (hr : 0 < r) (hc : FiniteCode A k r n) :
    (LocalConvex.count k n : ℝ)^r ≤ (2 * x ^ (r+1))^n := by
  obtain ⟨records,hlen,hfits,hs⟩ := hc
  obtain ⟨C,hC,ho⟩ := finite_peak records hfits
  have hh : (C:ℝ)^r ≤ x ^ (n*(r+1)) := by
    obtain ho | ⟨L,hL,rfl⟩ := ho
    · rw [ho,Nat.cast_zero,zero_pow hr.ne']
      exact pow_nonneg (by linarith) _
    · exact hL.bound hx hb
  have ht : (LocalConvex.count k n : ℝ) ≤ (records.length:ℝ)*C := by
    exact_mod_cast le_trans hs hC
  apply le_trans (pow_le_pow_left₀ (by positivity) ht r)
  rw [mul_pow,mul_pow,← pow_mul, Nat.mul_comm (r+1)]
  exact mul_le_mul (by exact_mod_cast hlen) hh (by positivity) (by positivity)

end ConvexGrowth
