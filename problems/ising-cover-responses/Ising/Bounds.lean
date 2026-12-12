import Ising.Edges

/-!
For each coefficient, prove monotonicity in all edge sets at once.
An isolated disagreement accounts for the strict drop in degree.
-/
noncomputable section
namespace Ising.Data

variable {V A : Type*} [Fintype V] [DecidableEq V] {G : Data V A}
  {F B C : Finset A} {k : ℕ}

structure Bounds (G : Data V A) (k : ℕ) : Prop where
  good : ∀ F x, Good k (G.g F x)
  state : ∀ ⦃F B⦄, F ⊆ B → ∀ x, Good k (G.g B x - G.g F x)

theorem Bounds.ratio (hb : G.Bounds k) (h : F ⊆ B) : Good k (G.ratio F B) :=
  G.good_ratio (hb.state h)

theorem Bounds.empty (hb : G.Bounds k) (hB : F ⊆ B) (hC : F ⊆ C) (v : V) :
    Good k (G.pair F [] v * (s⁻¹ * (G.Z B)⁻¹ * (G.Z C)⁻¹)) := by
  have he : G.pair F [] v * (s⁻¹ * (G.Z B)⁻¹ * (G.Z C)⁻¹) =
      G.ratio F B * G.ratio F C * G.g F v := by
    rw [pair_nil,Data.ratio,Data.ratio]
    calc
      _ = G.Z F * (G.Z B)⁻¹ * ((G.Z C)⁻¹ * (G.Z F * G.g F v)) := by rw [Z_g]; ring
      _ = _ := by ring
  rw [he]
  exact ((hb.ratio hB).mul (hb.ratio hC)).mul (hb.good _ _)

theorem Bounds.isolated (hb : G.Bounds k) (hB : F ⊆ B) (hC : F ⊆ C) (v : V) (L : List V)
    (hne : L ≠ []) (hs : ∀ x ∈ L, G.free F x) :
    Good (k+1) (G.pair F L v * (s⁻¹ * (G.Z B)⁻¹ * (G.Z C)⁻¹)) := by
  generalize he : L.length = n
  induction n using Nat.strong_induction_on generalizing L with
  | h n ih =>
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil L hne
    rcases G.remove_isolated (hs x hx) L hx v with h | h
    · rw [h,zero_mul]; exact Good.zero
    rw [h, mul_assoc, mul_assoc]
    apply Good.shift
    apply (Good.const (by norm_num : (0:ℝ) ≤ 1/2)).mul
    by_cases h0 : dropSite x L = []
    · rw [h0]; exact hb.empty hB hC v
    have hl : (dropSite x L).length < L.length := by
      exact List.length_filter_lt_length_iff_exists.mpr ⟨x,hx,by simp⟩
    exact (ih (dropSite x L).length (hl.trans_eq he) _ h0 (fun y hy => hs y (List.mem_filter.mp hy).1) rfl).down (by omega)

theorem Bounds.pairs (hb : G.Bounds k) (hB : F ⊆ B) (hC : F ⊆ C) (v : V) (L : List V)
    (hne : L ≠ []) :
    Good (k+1) (G.pair F L v * (s⁻¹ * (G.Z B)⁻¹ * (G.Z C)⁻¹)) := by
  classical
  induction F using Finset.strongInductionOn generalizing L with
  | _ F ih =>
    by_cases hs : ∀ x ∈ L, G.free F x
    · exact hb.isolated hB hC v L hne hs
    unfold free at hs
    push_neg at hs
    obtain ⟨x,hx,a,ha,hal⟩ := hs
    have ht : G.left a ∈ L ∨ G.right a ∈ L := by
      by_cases h : G.left a = x
      · exact Or.inl (h.symm ▸ hx)
      · exact Or.inr ((hal h).symm ▸ hx)
    have h := G.pair_peel (show a ∉ F.erase a by simp) L v ht
    rw [Finset.insert_erase ha] at h
    have ind (D : List V) (hD : D ≠ []) :=
      ih (F.erase a) (Finset.erase_ssubset ha)
        ((Finset.erase_subset _ _).trans hB) ((Finset.erase_subset _ _).trans hC) D hD
    let d := s⁻¹ * (G.Z B)⁻¹ * (G.Z C)⁻¹
    have hd : Good (k+1) (2 * G.pair F L v * d) := by
      rw [h, add_mul, add_mul, mul_assoc, mul_assoc, mul_assoc]
      have hp := G.pos a
      have hq := G.le a
      exact (((Good.const (add_nonneg hp hp)).mul (ind L hne)).add
        ((Good.const (sq_nonneg _)).mul (ind _ (by simp)))).add
          ((Good.const (sub_nonneg.mpr (by nlinarith : G.b a ^ 2 ≤ 1))).mul (ind _ (by simp)))
    have hh := (Good.const (by norm_num : (0:ℝ) ≤ 1/2)).mul hd
    rw [← mul_assoc (c (1/2)) _ d, ← mul_assoc (c (1/2)) 2,half_twice,one_mul] at hh
    exact hh

theorem g_isolated (G : Data V A) (F : Finset A) (x : V)
    (hx : G.free F x) : G.g F x = 1 := by
  have hm : G.M F x = G.Z F * s := by
    rw [M, G.resample hx (fun σ => sign (σ x)), Z, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Fintype.sum_bool, Function.update_self, sign, mul_one, mul_neg,
      ← sub_eq_add_neg, site_diff]
  rw [g, hm, mul_assoc (G.Z F), s_inv, mul_one, inv_Z]

theorem Bounds.one_step [DecidableEq A] (hb : G.Bounds k) {a : A} (ha : a ∉ F) (x : V) :
    Good (k+1) (G.g (insert a F) x - G.g F x) := by
  rw [G.g_step ha, add_mul]
  have sub := Finset.subset_insert a F
  exact (Good.const (sub_nonneg.mpr (G.le a))).mul
    ((hb.pairs (Finset.Subset.refl F) sub _ _ (by simp)).add
      (hb.pairs (Finset.Subset.refl F) sub _ _ (by simp)))

theorem Bounds.mono_next (hb : G.Bounds k) (h : F ⊆ B) (x : V) :
    Good (k+1) (G.g B x - G.g F x) := by
  classical
  have aux (D : Finset A) :
      Good (k+1) (G.g (D ∪ F) x - G.g F x) := by
    induction D using Finset.induction_on with
    | empty => rw [Finset.empty_union,sub_self]; exact Good.zero
    | @insert a D ha ih =>
      rw [Finset.insert_union]
      by_cases he : a ∈ D ∪ F
      · rw [Finset.insert_eq_of_mem he]; exact ih
      exact (hb.one_step he x).sub_chain ih
  simpa only [Finset.union_eq_left.mpr h] using aux B

theorem bounds (G : Data V A) (k : ℕ) : G.Bounds k := by
  induction k with
  | zero =>
    constructor
    · intro F x n hn
      have : n = 0 := by omega
      rw [this,atN,PowerSeries.coeff_zero_eq_constantCoeff_apply]
      change 0 ≤ ct (G.g F x)
      rw [ct_g]; exact zero_le_one
    · intro F B _ x n hn
      have : n = 0 := by omega
      rw [this,atN,PowerSeries.coeff_zero_eq_constantCoeff_apply,map_sub]
      change 0 ≤ ct (G.g B x) - ct (G.g F x)
      rw [ct_g,ct_g,sub_self]
  | succ k ih =>
    refine ⟨?_,fun _ _ h x => ih.mono_next h x⟩
    intro F x
    have h := ih.mono_next (Finset.empty_subset F) x
    rw [G.g_isolated ∅ x (by simp [free])] at h
    simpa only [sub_add_cancel] using h.add Good.one

/-- Adding arbitrary ferromagnetic edges increases every coefficient
of the magnetization of any fixed spin divided by tanh h. -/
theorem q_mono (G : Data V A) (h : F ⊆ B) (x : V) (k : ℕ) :
    G.q F x k ≤ G.q B x k := by
  have hx := (G.bounds k).state h x k le_rfl
  rw [map_sub] at hx
  exact sub_nonneg.mp hx

theorem q_nonneg (G : Data V A) (F : Finset A) (x : V) (k : ℕ) :
    0 ≤ G.q F x k := (G.bounds k).good F x k le_rfl

theorem ratio_nonneg (G : Data V A) (h : F ⊆ B) (k : ℕ) :
    0 ≤ atN k (G.ratio F B) := (G.bounds k).ratio h k le_rfl

end Ising.Data
