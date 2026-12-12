import ConvexGrowth.Steps
import ConvexGrowth.Scaled
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod

/-! Exact finite cardinalities from the walk-permutation correspondence. -/
namespace ConvexGrowth.Window
open List
noncomputable section

def Returns (k W m : ℕ) := {c : Commands // closed k W c ∧ c.length=m}

variable {k W V m n : ℕ} {c : Commands} {s : State}

def realize (a : Returns k W m) : ↥(framed k (m+2)) :=
  ⟨0::1::write 2 a.val,by simpa only [a.property.2] using closed_perm a.property.1⟩

theorem realize_injective : Function.Injective (realize (k:=k) (W:=W) (m:=m)) := by
  intro a b he
  have hh := congrArg Subtype.val he
  apply Subtype.ext
  exact write_inj a.property.1.1 b.property.1.1 (cons.inj (cons.inj hh).2).2

instance returns_finite (k W m : ℕ) : Fintype (Returns k W m) :=
  Fintype.ofInjective _ realize_injective

def returnCount (k W m : ℕ) := Fintype.card (Returns k W m)

theorem return_le (k W m : ℕ) : returnCount k W m ≤ frameCount k (m+2) := by
  simpa only [returnCount,frameCount,Fintype.card_coe] using
    Fintype.card_le_of_injective _ (realize_injective (k:=k) (W:=W) (m:=m))

theorem return_eq (k : ℕ) (hw : m+1 ≤ W) : returnCount k W m = frameCount k (m+2) := by
  have hh : Function.Surjective (realize (k:=k) (W:=W) (m:=m)) := by
    intro p
    obtain ⟨c,hc,hl,he⟩ := framed_walk p.property (W:=W) (by omega)
    exact ⟨⟨c,hc,by omega⟩,Subtype.ext he⟩
  apply Nat.le_antisymm (return_le _ _ _)
  simpa only [returnCount,frameCount,Fintype.card_coe] using Fintype.card_le_of_surjective _ hh

theorem allowed_mono (hw : W ≤ V) (hc : Allowed k W s c) : Allowed k V s c := by
  induction c generalizing s with
  | nil => trivial
  | cons a c ih =>
    rcases a with ⟨d,r⟩
    rw [Allowed] at hc ⊢
    exact ⟨⟨hc.1.1.trans hw,hc.1.2⟩,ih hc.2⟩

theorem return_mono (hw : W ≤ V) (k m : ℕ) : returnCount k W m ≤ returnCount k V m := by
  let f : Returns k W m → Returns k V m := fun a =>
    ⟨a.val,⟨allowed_mono hw a.property.1.1,a.property.1.2⟩,a.property.2⟩
  exact Fintype.card_le_of_injective f (fun _ _ he => Subtype.ext (congrArg (fun t : Returns k V m => t.val) he))

theorem closed_append {p q : Commands} (hp : closed k W p) (hq : closed k W q) :
    closed k W (p++q) := by
  have ha : ∀ s, Allowed k W s p → lastState s p = root →
      Allowed k W s (p++q) ∧ lastState s (p++q) = root := by
    clear hp
    induction p with
    | nil =>
      intro s _ he
      change s=root at he
      subst s
      exact hq
    | cons a p ih =>
      rcases a with ⟨d,r⟩
      intro s hs he
      rw [Allowed] at hs
      obtain ⟨hl,hu⟩ := ih _ hs.2 he
      exact ⟨⟨hs.1,hl⟩,hu⟩
  exact ha root hp.1 hp.2

theorem return_mul (k W m n : ℕ) :
    returnCount k W m * returnCount k W n ≤ returnCount k W (m+n) := by
  let f : Returns k W m × Returns k W n → Returns k W (m+n) :=
    fun a => ⟨a.1.val++a.2.val, closed_append a.1.property.1 a.2.property.1,by
      rw [length_append,a.1.property.2,a.2.property.2]⟩
  unfold returnCount
  rw [← Fintype.card_prod]
  apply Fintype.card_le_of_injective f
  intro a b he
  have hh : a.1.val++a.2.val = b.1.val++b.2.val := congrArg Subtype.val he
  have hl := a.1.property.2.trans b.1.property.2.symm
  exact Prod.ext (Subtype.ext (append_inj_left hh hl)) (Subtype.ext (append_inj_right hh hl))

theorem loop_one (k W : ℕ) : closed k W [(0,1)] := by
  refine ⟨⟨⟨by omega,?_,?_,?_⟩,trivial⟩,?_⟩
  · simp [root]
  · simp [root]
  · simp [Gap,root]
  · simp [lastState,advance,root,Finset.filter_singleton]

theorem return_pos (k W n : ℕ) : 1 ≤ returnCount k W n := by
  induction n with
  | zero =>
    exact Fintype.card_pos_iff.mpr ⟨⟨[],⟨trivial,rfl⟩,rfl⟩⟩
  | succ n ih =>
    have h : 1 ≤ returnCount k W 1 := Fintype.card_pos_iff.mpr ⟨⟨_,loop_one k W,rfl⟩⟩
    exact (Nat.mul_le_mul ih h).trans (return_mul k W n 1)

end
end ConvexGrowth.Window

/-! The growth of closed walks at fixed W, then its limit as W grows.
The paper identifies the inner limit with a spectral radius. -/
namespace ConvexGrowth.Window
open Filter Topology
noncomputable section

def point (k W m : ℕ) := (returnCount k W m : ℝ)^((m:ℝ)⁻¹)

def roots (k W : ℕ) := point k W '' {m | 0 < m}

def walkRate (k W : ℕ) := sSup (roots k W)

variable {A : Block → Prop} {k W V m : ℕ}

theorem point_le (k W m : ℕ) : point k W m ≤ scaled k m :=
  Real.rpow_le_rpow (by positivity) (by exact_mod_cast return_le k W m) (by positivity)

theorem one_le_point (k W m : ℕ) : 1 ≤ point k W m :=
  Real.one_le_rpow (by exact_mod_cast return_pos k W m) (by positivity)

theorem roots_bdd (hk : k ≥ 3) (W : ℕ) : rate k ∈ upperBounds (roots k W) := by
  rintro _ ⟨m,hm,rfl⟩
  exact (point_le k W m).trans (scaled_bound hk hm)

theorem point_rate (hk : k ≥ 3) (W : ℕ) (hm : 0 < m) :
    point k W m ≤ walkRate k W :=
  le_csSup ⟨_,roots_bdd hk W⟩ ⟨m,hm,rfl⟩

theorem walkRate_le (hk : k ≥ 3) (W : ℕ) : walkRate k W ≤ rate k :=
  csSup_le ⟨point k W 1,1,by exact Nat.zero_lt_one,rfl⟩ (roots_bdd hk W)

theorem walkRate_mono (hk : k ≥ 3) : Monotone (walkRate k) := by
  intro W V hw
  apply csSup_le (show (roots k W).Nonempty from ⟨point k W 1,1,Nat.zero_lt_one,rfl⟩)
  rintro _ ⟨m,hm,rfl⟩
  apply le_trans _ (point_rate hk V hm)
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast return_mono hw k m) (by positivity)

theorem return_power (k W m b l : ℕ) :
    returnCount k W m ^ b ≤ returnCount k W (l+m*b) := by
  induction b with
  | zero => simpa using return_pos k W l
  | succ b ih =>
    rw [pow_succ,Nat.mul_succ,← Nat.add_assoc]
    exact (Nat.mul_le_mul_right _ ih).trans (return_mul k W _ _)

theorem return_copies (k W : ℕ) (hm : 0 < m) :
    Copies (returnCount k W) m (returnCount k W m) := by
  refine ⟨hm,0,?_⟩
  intro b _ n hn
  have hh := return_power k W m (2*b) (n-m*(2*b))
  rwa [Nat.sub_add_cancel (by omega : m*(2*b) ≤ n)] at hh

theorem inner_limit (hk : k ≥ 3) (W : ℕ) :
    Tendsto (point k W) atTop (𝓝 (walkRate k W)) := by
  apply tendsto_order.mpr
  constructor
  · intro q hq
    by_cases h : q < 1
    · exact Eventually.of_forall (fun n => h.trans_le (one_le_point k W n))
    obtain ⟨t,ht,ht'⟩ := exists_between hq
    have hu : 1 < t := by linarith
    have hh : ∃ m, 0 < m ∧ t < point k W m := by
      by_contra! h₁
      apply not_lt.mpr _ ht'
      apply csSup_le (show (roots k W).Nonempty from ⟨point k W 1,1,Nat.zero_lt_one,rfl⟩)
      rintro _ ⟨m,hm,rfl⟩
      exact h₁ m hm
    obtain ⟨m,hm,hf⟩ := hh
    unfold point at hf
    rw [← pow_lt_pow_iff_left₀ (by linarith) (by positivity) hm.ne',
      Real.rpow_inv_natCast_pow (by positivity) hm.ne'] at hf
    exact ((return_copies k W hm).eventual hu hf).mono (fun n hn => ht.trans_le hn)
  · intro q hq
    filter_upwards [eventually_ge_atTop (1:ℕ)] with m hm
    exact (point_rate hk W hm).trans_lt hq

theorem outer_limit (hk : k ≥ 3) (hs : FramedStacks A k) (hc : CodeLaw A k) :
    Tendsto (walkRate k) atTop (𝓝 (rate k)) := by
  apply tendsto_order.mpr
  constructor
  · intro q hq
    have hh := (scaled_growth hk hs hc).eventually (lt_mem_nhds hq)
    obtain ⟨m,hm,hl⟩ := (hh.and (eventually_ge_atTop (1:ℕ))).exists
    filter_upwards [eventually_ge_atTop (m+1)] with W hw
    have he : point k W m = scaled k m := by rw [point,return_eq k hw,scaled]
    exact (lt_of_lt_of_eq hm he.symm).trans_le (point_rate hk W hl)
  · intro q hq
    exact Eventually.of_forall (fun _ => (walkRate_le hk _).trans_lt hq)

end
end ConvexGrowth.Window
