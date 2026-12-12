import LastEntry.Threshold

/-! List the merges by outgoing width and the number of untouched
units on their left. This counts operations, including the unary ones. -/

namespace LastEntry
open PoweredCatalan Op Finset

abbrev PairN := (_i : ℕ) × ℕ

def positions (k : ℕ) := (range (k+1)).sigma (fun j => range (j+1))

def atPos (k : ℕ) (p : PairN) : Op :=
  join p.2 (k-p.1) (p.1-p.2)

variable {j i k : ℕ}

theorem mem_pos : (⟨j,i⟩ : PairN) ∈ positions k ↔ j ≤ k ∧ i ≤ j := by
  simp [positions,Nat.lt_succ_iff]

theorem positions_eq (k : ℕ) :
    choices (k+1) = insert leaf ((positions k).image (atPos k)) := by
  ext o
  rw [mem_choices,mem_insert,mem_image]
  cases o with
  | leaf => simp [Fits]
  | join i d r =>
    constructor
    · intro h
      rw [Fits] at h
      exact .inr ⟨⟨i+r,i⟩,mem_pos.mpr (by omega),by simp [atPos]; omega⟩
    · rintro (he|⟨⟨j,l⟩,h,e⟩)
      · contradiction
      rw [mem_pos] at h
      simp only [atPos,Op.join.injEq] at e
      obtain ⟨rfl,rfl,rfl⟩ := e
      rw [Fits]; omega

theorem sum_choices (k : ℕ) (f : Op → ℤ) :
    ∑ o ∈ choices (k+1), f o = f leaf +
      ∑ j ∈ range (k+1), ∑ i ∈ range (j+1), f (join i (k-j) (j-i)) := by
  rw [positions_eq,sum_insert,sum_image,positions,sum_sigma]
  · rfl
  · rintro ⟨j,i⟩ h ⟨p,l⟩ g he
    rw [mem_pos] at h g
    simp [atPos] at he ⊢
    omega
  · simp [atPos]

def fee (b z y : ℤ) (low : Bool) (o : Op) : ℤ :=
  if low ∧ o = leaf then 0 else
    z ^ hit o * y ^ births o * b ^ (if low ∧ flag o then 0 else tick o)

def mute (b z y : ℤ) (o : Op) : ℤ :=
  if tick o = 0 then fee b z y false o else 0

def advance (w : Op → ℤ) (u : Col) (k : ℕ) :=
  ∑ o ∈ choices (k+1), w o * u (act (k+1) o - 1)

variable (b z y : ℤ) (u : Col) (low : Bool)

@[simp] theorem fee_leaf : fee b z y low leaf = if low then 0 else y := by
  cases low <;> simp [fee,flag,births,hit,tick]

theorem fee_join (i d r : ℕ) :
    fee b z y low (join i d r) =
      (if r = 0 then z else 1) *
        (if d = 0 ∧ (low ∨ i ≠ 0) then 1 else b) := by
  cases r <;> cases d <;> cases i <;> cases low <;>
    simp [fee,hit,flag,tick,births]

theorem mute_join (i d r : ℕ) :
    mute b z y (join i d r) =
      if d = 0 ∧ i ≠ 0 then (if r = 0 then z else 1) else 0 := by
  rw [mute,fee_join,tick]
  by_cases hd : d = 0 ∧ i ≠ 0 <;> simp [hd]

theorem act_join (h : i ≤ j) (d k : ℕ) :
    act k (join i d (j-i)) - 1 = j := by
  rw [act]; omega

theorem hit_sum (j : ℕ) :
    ∑ i ∈ range (j+1), (if j-i = 0 then z else (1:ℤ)) = mu z j := by
  rw [sum_range_succ]
  have he : ∑ i ∈ range j, (if j-i = 0 then z else (1:ℤ)) = j := by
    calc
      _ = ∑ _i ∈ range j, (1:ℤ) := by
        apply sum_congr rfl
        intro i hi
        rw [if_neg (by have := mem_range.mp hi; omega)]
      _ = _ := by simp
  rw [he,Nat.sub_self,if_pos rfl]; rfl

theorem sum_positions (k : ℕ) (w : Op → ℤ) :
    advance w u k = w leaf * u (k+1) +
       ∑ j ∈ range (k+1), (∑ i ∈ range (j+1), w (join i (k-j) (j-i))) * u j := by
  rw [advance,sum_choices]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [act_join (Nat.le_of_lt_succ (mem_range.mp hi))]

end LastEntry
