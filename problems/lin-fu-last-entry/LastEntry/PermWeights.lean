import LastEntry.WeighCuts

/-! The two boundary conditions for permutations. -/

noncomputable section
namespace LastEntry
open PoweredCatalan Finset

def reward (b z y : ℤ) (w : Word) : ℤ :=
  z ^ lmin w * y ^ asc w * b ^ rmax w

def chosen (b z y : ℤ) (t : ℕ) (w : Word) : ℤ :=
  if t < w.getLastD 0 then reward b z y w else 0

def permSum (b y z : ℤ) : Series := fun t a =>
  ∑ w ∈ avoiders a, chosen b z y t w

variable {a w : Word} {M t : ℕ} (b z y : ℤ)

theorem last_default (hw : w ≠ []) (d e : ℕ) :
    w.getLastD d = w.getLastD e := by
  cases w with
  | nil => contradiction
  | cons x w => rw [List.getLastD_cons,List.getLastD_cons]

theorem last_mem (hw : w ≠ []) : w.getLastD 0 ∈ w := by
  induction w with
  | nil => contradiction
  | cons x w ih =>
    rw [List.getLastD_cons]
    by_cases h : w = []
    · simp [h]
    · rw [last_default h x 0]
      exact .tail _ (ih h)

theorem last_perm (ha : above t a) (h : w.Perm a) (hn : a ≠ []) :
    t < w.getLastD 0 := by
  have hw : w ≠ [] := fun he => hn ((he ▸ h.symm : a.Perm []).eq_nil)
  exact ha _ (h.mem_iff.mp (last_mem hw))

theorem total_law (ha : Alphabet M a) (hg : above t a) :
    permSum b y z t a + unitS t a = closedTable b z y t a := by
  rw [permSum,table_closed _ _ _ ha]
  by_cases hn : a = []
  · subst a
    have he : avoiders [] = {[]} := by
      ext w
      rw [mem_avoiders,mem_singleton]
      exact ⟨fun h => h.1.eq_nil,by rintro rfl; exact ⟨.nil,avoid_nil⟩⟩
    simp [he,chosen,unitS,closed,paths,width,filter_singleton,bill]
  rw [unitS,if_neg hn,add_zero]
  let f := fun v : View => z^v.l * y^v.a * b^v.b
  refine Eq.trans ?_ ((match_all ha false f).trans ?_)
  · apply sum_congr rfl
    intro w hw
    rw [chosen,if_pos (last_perm hg (mem_avoiders.mp hw).1 hn)]
    rfl
  · apply sum_congr rfl
    intro s hs
    have hl := (mem_closed.mp hs).1
    rw [bill_above _ _ _ (by rw [hl]; exact hg)]
    rfl

theorem opening_law (ha : Alphabet M a) (hg : above t a) :
    y * permSum b y 1 t a + unitS t a = openSum b y t a := by
  by_cases hn : a = []
  · subst a
    rw [show permSum b y 1 t [] = 0 by
      apply sum_eq_zero
      intro w hw
      rw [(mem_avoiders.mp hw).1.eq_nil]
      simp [chosen]]
    simp [unitS,openSum,nonempty,paths,bill]
  have hh := total_law b 1 y ha hg
  rw [unitS,if_neg hn,add_zero] at hh ⊢
  rw [hh,table_closed _ _ _ ha,mul_sum,openSum,mul_sum]
  have he := swap_pivot ha (fun _ _ l d => y^l * b^d)
  refine Eq.trans ?_ (he.trans ?_)
  · apply sum_congr rfl
    intro s hs
    have hl := (mem_closed.mp hs).1
    rw [bill_above _ _ _ (by rw [hl]; exact hg),nonempty,if_neg hn,pow_succ,one_pow]
    ring
  · apply sum_congr rfl
    intro s hs
    have hl := (mem_paths.mp hs).1
    rw [bill_above _ _ _ (by rw [hl]; exact hg),pow_add,one_pow]
    ring

theorem from_marks (ha : Alphabet M a) (ht : t < M) :
    closedTable b z y t a =
      ∑ w ∈ avoiders a, pay b z y t (observe true (permView M w)) := by
  rw [table_closed _ _ _ ha,match_all ha true]
  apply sum_congr rfl
  intro s hs
  exact bill_view b z y (by rw [(mem_closed.mp hs).1]; exact ha.nodup) ht

end LastEntry
