import LastEntry.LowSums

/-! Prefixes ending in zero or one, weighted by the number of zeros
minus one. Every nonempty inversion sequence starts with a zero. -/

noncomputable section
namespace LastEntry
open PoweredCatalan Finset
open scoped Classical

def height (w : Word) : ℕ := w.count 0 - 1

def zeroEnd (n : ℕ) (u : Col) := ∑ p ∈ endsAt 0 (1+n), u (height p)
def oneEnd (n : ℕ) (u : Col) := ∑ p ∈ endsAt 1 (2+n), u (height p)

variable {x n i : ℕ} {p s : Word}

theorem first_zero (hp : p ≠ []) (hb : Bound 0 p) : 0 ∈ p := by
  cases p with
  | nil => contradiction
  | cons a p => rw [hb.head]; exact .head _

theorem has_zero (hp : p ∈ ledge x i) : 0 ∈ p := by
  obtain ⟨hl,hb,_⟩ := mem_ledge.mp hp
  exact first_zero (by intro h; simp [h] at hl; omega) hb

theorem height_succ (hz : 0 ∈ p) : height p + 1 = p.count 0 :=
  Nat.sub_add_cancel (List.count_pos_iff.mpr hz)

theorem upper_no_zero (hs : Above x s) : s.count 0 = 0 := by
  rw [List.count_eq_zero]
  intro hz
  have := hs 0 hz
  omega

theorem break_ledge (n : ℕ) (f : Word → ℤ) :
    ∑ w ∈ ledge 1 n, f w =
      (∑ w ∈ endsAt 0 (2+n), f w) + ∑ w ∈ endsAt 1 (2+n), f w := by
  have hd : Disjoint (endsAt 0 (2+n)) (endsAt 1 (2+n)) := by
    rw [disjoint_left]
    intro a h g
    rw [mem_ends] at h g
    omega
  rw [← sum_union hd]
  apply sum_congr _ (fun _ _ => rfl)
  ext w
  rw [mem_union,mem_ends,mem_ends,ledge,mem_filter,← and_or_left]
  exact and_congr_right' (by omega)

theorem ground_ledge (n : ℕ) : ledge 0 n = endsAt 0 (1+n) := by
  ext w
  simp [ledge,endsAt]

theorem cut_drop_sum (hp : p ∈ ledge x i) (n : ℕ) (u : Col) :
    ∑ s ∈ upperPart x i n,
        (if No120 (p++s++[x]) then u (height (p++s++[x])) else 0) =
      ((n+i).choose i : ℤ) * u (height p + if x = 0 then 1 else 0) := by
  have he : (upperPart x i n).filter (fun s => No120 (p++s++[x])) = drops x i n := by
    ext s
    obtain ⟨hl,_,hn,hx⟩ := mem_ledge.mp hp
    have hc (ha : Above x s) : No120 (p++s++[x]) ↔ s.Pairwise (· ≥ ·) := by
      rw [List.append_assoc,cut_end (by intro h; simp [h] at hl; omega),cut_drop ha,
        and_iff_right hn]
      intro j hj
      rcases List.mem_append.mp hj with ht | ht
      · exact hx.trans (ha j ht).le
      · rwa [List.mem_singleton.mp ht]
    rw [mem_filter,mem_upper,drops,mem_filter,mem_box]
    constructor
    · rintro ⟨⟨hs,hb,ha,_⟩,hh⟩
      exact ⟨⟨hs,hb⟩,ha,(hc ha).mp hh⟩
    · rintro ⟨⟨hs,hb⟩,ha,hd⟩
      have hh := (cut_drop ha).mpr hd
      have hv : No120 s := by
        rw [no120_spec]
        intro p a b w h g j hj
        exact (no120_spec _).mp hh p a b (w++[x])
          (by rw [h,List.append_assoc]; rfl) g j (List.mem_append_left _ hj)
      exact ⟨⟨hs,hb,ha,hv⟩,(hc ha).mpr hd⟩
  rw [← sum_filter,he,← drops_card x,← nsmul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro s hs
  have hz := List.count_pos_iff.mpr (has_zero hp)
  congr 1
  simp only [height,List.count_append,upper_no_zero (mem_drops.mp hs).2.1]
  by_cases h : x = 0 <;> simp [h,List.count_cons]; omega

theorem end_recur (x n : ℕ) (u : Col) :
    ∑ w ∈ endsAt x (x+1+n+1), u (height w) =
      ∑ i ∈ range (n+1), (n.choose i : ℤ) *
        ∑ p ∈ ledge x i, u (height p + if x = 0 then 1 else 0) := by
  rw [ends_sum x _ (by omega),low_sum]
  apply sum_congr rfl
  intro i hi
  rw [mul_sum]
  apply sum_congr rfl
  intro p hp
  have := mem_range.mp hi
  rw [cut_drop_sum hp (n-i) u,Nat.sub_add_cancel (show i ≤ n by omega)]

end LastEntry
