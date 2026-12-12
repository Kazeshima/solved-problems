import LastEntry.Cuts

/-! The sum over all cuts is precisely the weighted prefix sum
operator on the terminal column. -/

namespace LastEntry
open PoweredCatalan Finset

def openSum (b y : ℤ) : Series := fun t a =>
  b ^ nonempty a * ∑ v ∈ paths 0 a, bill b 1 y t v

def cutWeight (b z y : ℤ) (t : ℕ) (u : Col) (c : Cut) : ℤ :=
  bill b z y t c.1 * ((if c.2 < width 1 c.1 - 1 then b else 1) * u c.2)

def layoutWeight (b z y : ℤ) (t : ℕ) (u : Col) (l : Word) (s v : Trace) : ℤ :=
  b ^ nonempty l * bill b 1 y t v *
    (bill b z y (max t (high l)) s * u (width 1 s - 1))

variable {M t : ℕ} {a p l : Word} (b z y : ℤ) (u : Col)

theorem cut_total (ha : Alphabet M a) (t : ℕ) :
    ∑ c ∈ cutsOf a, cutWeight b z y t u c =
      table b z y (phi b u) t a := by
  rw [cutsOf,sum_sigma,table_bill _ _ _ _ ha,sumEnd]
  apply sum_congr rfl
  intro w _
  simp only [cutWeight,← mul_sum]
  congr 1
  suffices hh : ∀ k : ℕ, 0 < k →
      (∑ i ∈ range k, (if i < k-1 then b else 1) * u i) = phi b u (k-1) from
    hh _ (width_pos (.inl (by decide : 0 < 1)))
  intro k hp
  cases k with
  | zero => omega
  | succ k =>
    rw [Nat.add_sub_cancel,sum_range_succ,phi_apply,if_neg (lt_irrefl k),one_mul,
      add_comm _ (u k),mul_sum]
    congr 1
    apply sum_congr rfl
    intro i hi
    rw [if_pos (mem_range.mp hi)]

theorem marker_price {s v w : Trace} (h : Weave s v w) :
    (if width 1 s - 1 < width 1 w - 1 then b else 1) =
      b ^ nonempty (labels v) := by
  have hh := h.sizes
  have hp := width_pos (s:=s) (.inl (by decide : 0 < 1))
  by_cases hv : v = []
  · subst v; simp [hh,width,nonempty]
  · have he := mt (width_zero (s:=v)).mp hv
    rw [if_pos (by omega),nonempty,if_neg (labels_ne.mpr hv),pow_one]

theorem layouts_total (ha : Alphabet M a) (hM : 0 < M) (t : ℕ) :
    (∑ i ∈ layouts M a, layoutWeight b z y t u i.1.2 i.2.1 i.2.2) =
      table b z y (phi b u) t a := by
  rw [← cut_total b z y u ha]
  apply sum_nbij (markCut a) (cut_valid ha) (cut_inj ha) (cut_surj ha hM)
  rintro ⟨⟨p,l⟩,s,v⟩ hi
  obtain ⟨hh,he,_,rfl⟩ := ok_layout ha hi
  simp only [cutWeight,markCut,pack,layoutWeight]
  rw [marker_price b hh,weave_bill b z y t hh (by rw [he]; exact ha)]
  ring

theorem single_split (ha : Alphabet M a) (ht : t < M) (h : Shard p l a) :
    openSum b y t l * table b z y u (max t (high l)) p =
      ∑ s ∈ paths 1 p, ∑ v ∈ paths 0 l,
        if high l < stop M s then layoutWeight b z y t u l s v else 0 := by
  have hp := ha.sub h.subLeft
  have hl := ha.sub h.subRight
  have hh := (high_test (lt_of_le_of_lt (Nat.zero_le _) ht)).mpr
    (fun i hi => (hl.2 i hi).2)
  rw [openSum,table_bill _ _ _ _ hp,sumEnd,mul_sum,mul_sum]
  apply sum_congr rfl
  intro s hs
  rw [sum_mul]
  apply sum_congr rfl
  intro v _
  rw [layoutWeight]
  split
  · rfl
  next hn =>
    have hv : (labels s).Nodup := by rw [(mem_paths.mp hs).1]; exact hp.nodup
    rw [bill_formula b z y hv (max_lt ht hh),if_neg (by omega)]
    ring

theorem cuts_law (ha : Alphabet M a) (t : ℕ) :
    (openSum b y ⋄ table b z y u) t a = table b z y (phi b u) t a := by
  have ht : t < max M (t+1) := lt_of_lt_of_le (Nat.lt_succ_self t) (le_max_right _ _)
  have he := upgrade ha t
  rw [← layouts_total b z y u he (Nat.lt_of_le_of_lt (Nat.zero_le _) ht),
      sum_pieces,conv_sum ha.nodup]
  apply sum_congr rfl
  rintro ⟨p,l⟩ hi
  exact single_split b z y u he ht (mem_splits.mp hi)

end LastEntry
