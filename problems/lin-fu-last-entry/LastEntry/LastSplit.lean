import LastEntry.PermWeights

/-! Splitting at the minimum with an active last-letter condition.
All right-to-left maximum values of the left factor below the new
threshold cease to be records. -/

noncomputable section
namespace LastEntry
open PoweredCatalan Finset

variable {a p l v w : Word} {M t x : ℕ} (b z y : ℤ)

theorem final_cons (l v : Word) (x : ℕ) :
    (l ++ x::v).getLastD 0 = (x::v).getLastD 0 := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.cons_append,List.getLastD_cons,last_default (by simp) j 0,ih]

theorem final_nonempty (hv : v ≠ []) (x : ℕ) :
    (x::v).getLastD 0 = v.getLastD 0 := by
  cases v with
  | nil => contradiction
  | cons i v => rw [List.getLastD_cons,last_default (by simp) x 0]

theorem kept_count (hs : Separate x M l v) (hv : v ≠ [])
    (ht : high v < riseTop M l) :
    rmax (l ++ x::v) =
      rmax l - (((records l).filter (· < riseTop M l)).filter (· ≤ high v)).card +
      rmax v := by
  have he : ((records l).filter (· < riseTop M l)).filter (· ≤ high v) =
      ((records l).filter (· < riseTop M l)).filter (· < high v) := by
    ext i
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨hi,hg⟩,hd⟩
      have hh : i ≠ high v := by
        intro e
        subst i
        exact List.disjoint_left.mp hs.apart (mem_records hi) (high_mem hv)
      exact ⟨⟨hi,hg⟩,lt_of_le_of_ne hd hh⟩
    · exact fun h => ⟨h.1,h.2.le⟩
  have hc : (((records l).filter (· < riseTop M l)).filter (· < high v)).card ≤ rmax l :=
    card_le_card ((filter_subset _ _).trans (filter_subset _ _))
  rw [hs.rmax_glue ht,he,nonempty,if_neg hv]
  omega

theorem glue_price (hx : x ≤ t) (hs : Separate x M l v) :
    (if high v < riseTop M l then chosen b z y t (l ++ x::v) else 0) =
      z*y * (chosen b 1 y t v *
        pay b z y (max t (high v)) (observe true (permView M l))) := by
  rw [chosen,chosen,final_cons]
  by_cases hv : v = []
  · subst v
    simp [not_lt.mpr hx]
  rw [final_nonempty hv]
  by_cases hw : t < v.getLastD 0
  · have hh := lt_of_lt_of_le hw (le_high (last_mem hv))
    rw [if_pos hw,if_pos hw,max_eq_right hh.le]
    simp only [pay,observe,permView]
    split
    next ht =>
      rw [reward,reward,hs.lcount,hs.ascent_count,kept_count hs hv ht,nonempty,if_neg hv]
      simp only [pow_add,pow_one,one_pow]
      ring
    · ring
  · simp only [if_neg hw,ite_self,zero_mul,mul_zero]

theorem chosen_split (ha : Alphabet M (x :: a)) :
    permSum b y z t (x::a) =
    ∑ i ∈ splits a, ∑ l ∈ avoiders i.1, ∑ v ∈ avoiders i.2,
      if high i.2 < riseTop M l then chosen b z y t (l ++ x::v) else 0 := by
  symm
  rw [← sum_pieces a avoiders avoiders (riseTop M)
    (fun _ l v => chosen b z y t (l ++ x::v)),permSum]
  apply sum_nbij (paste x) (paste_ok ha) (paste_inj ha) (paste_surj ha)
  intro i _
  rfl

theorem one_block (ha : Alphabet M (x::a)) (hx : x ≤ t) (ht : t < M)
    (h : Shard p w a) :
    (∑ l ∈ avoiders p, ∑ v ∈ avoiders w,
      if high w < riseTop M l then chosen b z y t (l ++ x::v) else 0) =
      z*y * (permSum b y 1 t w * closedTable b z y (max t (high w)) p) := by
  have hg := ha.cons.2.2
  have hp := hg.sub h.subLeft
  have hw := hg.sub h.subRight
  have hh : high w < M := (high_test (ha.cons.1.1.trans ha.cons.1.2)).mpr (fun i hi => (hw.2 i hi).2)
  rw [from_marks _ _ _ hp (max_lt ht hh),permSum,mul_sum,mul_sum]
  apply sum_congr rfl
  intro l hl
  rw [sum_mul,mul_sum]
  apply sum_congr rfl
  intro v hv
  have pl := (mem_avoiders.mp hl).1
  have pv := (mem_avoiders.mp hv).1
  have hs := Separate.of_perm ha ((pl.append pv).trans h.perm)
  rw [← high_perm pv]
  exact glue_price b z y hx hs

theorem split_law (ha : Alphabet M (x::a)) (hx : x ≤ t) :
    permSum b y z t (x::a) =
      z*y * (permSum b y 1 ⋄ closedTable b z y) t a := by
  have hg := upgrade ha t
  have ht : t < max M (t+1) := lt_of_lt_of_le (Nat.lt_succ_self t) (le_max_right _ _)
  rw [chosen_split b z y hg,conv_sum ha.cons.2.2.nodup,mul_sum]
  apply sum_congr rfl
  rintro ⟨p,w⟩ hi
  exact one_block b z y hg hx ht (mem_splits.mp hi)

theorem perm_rules : Rules b y (openSum b y) (permSum b y) where
  cuts ha t z u := cuts_law b z y u ha t
  total ha hg z := total_law b z y ha hg
  opening ha hg := opening_law b y ha hg
  split ha hx z := split_law b z y ha hx

theorem perm_table (ha : Alphabet M a) (t : ℕ) :
    permSum b y z t a + unitS t a = wanted b z y t a :=
  (perm_rules b y).answer ha t z

end LastEntry
