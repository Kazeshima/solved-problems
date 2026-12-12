import ConvexGrowth.Frame
import ConvexGrowth.Supremum

/-! Framed permutations form a supermultiplicative subfamily, and
their root counts are bounded pointwise by the ordinary lower rate. -/
namespace ConvexGrowth
open ConvexPatterns Filter Topology
noncomputable section

def frameRoot (k n : ℕ) := (frameCount k n : ℝ)^((n:ℝ)⁻¹)

def FramedStacks (A : Block → Prop) (k : ℕ) :=
  ∀ a, A a → Copies (frameCount k) a.period a.choices

variable {A : Block → Prop} {k m F : ℕ}

theorem frame_power (k m b : ℕ) {l : ℕ} (hl : 2 ≤ l) :
    frameCount k m ^ b ≤ frameCount k (l+m*b) := by
  induction b with
  | zero => simpa using frame_pos k hl
  | succ b ih =>
    rw [pow_succ,Nat.mul_succ,← Nat.add_assoc]
    exact (Nat.mul_le_mul_right _ ih).trans (frame_mul k _ _)

theorem frame_copies (k : ℕ) (hm : 2 ≤ m) :
    Copies (frameCount k) m (frameCount k m) := by
  refine ⟨by omega,2,?_⟩
  intro b _ n hn
  have hh := frame_power k m (2*b) (by omega : 2 ≤ n-m*(2*b))
  rwa [Nat.sub_add_cancel (by omega : m*(2*b) ≤ n)] at hh

theorem to_repeat (h : Copies (frameCount k) m F) : Repeatable k m F := by
  obtain ⟨hm,P,hp⟩ := h
  exact ⟨hm,P,fun b hb n hn => (hp b hb n hn).trans (frame_le _ _)⟩

theorem FramedStacks.stacks (hs : FramedStacks A k) : Stacks A k :=
  fun a ha => to_repeat (hs a ha)

theorem frame_bound (hk : k ≥ 3) (hm : 2 ≤ m) :
    frameRoot k m ≤ rate k := by
  have hp := one_lt_rate hk
  have hh := (to_repeat (frame_copies k hm)).bound hk
  apply le_trans (Real.rpow_le_rpow (by positivity) hh (by positivity : 0 ≤ (m:ℝ)⁻¹))
  exact (Real.pow_rpow_inv_natCast (by linarith) (by omega : m ≠ 0)).le

end
end ConvexGrowth
