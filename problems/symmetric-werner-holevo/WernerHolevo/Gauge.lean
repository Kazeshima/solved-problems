import WernerHolevo.Painting

noncomputable section
namespace WernerHolevo
open scoped ComplexConjugate BigOperators
open Finset

variable {V A : Type} [Fintype V]

omit [Fintype V] in
theorem UnitPhase.scale {u : ℂ} (hu : UnitPhase u) (x y : ℂ) :
    x*u * conj (y*u) = x * conj y := by
  rw [map_mul, mul_mul_mul_comm, show u * conj u = 1 from hu, mul_one]

theorem Good.gauge {M : Mat V} (h : Good M) (g : V → ℂ) (hg : ∀ a, UnitPhase (g a)) :
    Good (fun a b => M a b * g a * g b) where
  symm a b := by rw [h.symm]; ring
  gram a c := by
    have move (b : V) :
        M a b * g a * g b * conj (M c b * g c * g b) =
        M a b * conj (M c b) * (g a * conj (g c)) := by
      rw [(hg b).scale, map_mul, mul_mul_mul_comm]
    simp_rw [move]
    rw [← sum_mul, h.gram]
    by_cases hac : a = c
    · subst c
      rw [show g a * conj (g a) = 1 from hg a, mul_one]
    simp [hac]

def edgeMark (h : ℕ) (u v : Mark) : Mark :=
  ⟨u.freq + v.freq - h, u.angle + v.angle⟩

theorem edgeMark_comm (h u v) : edgeMark h u v = edgeMark h v u := by
  unfold edgeMark
  simp [Nat.add_comm]

def vertexPhase (t : Bool) (z : ℂ) (u : Mark) := layer t u.angle * z ^ u.freq

theorem edgeMark_value (t : Bool) (z : ℂ) (h : ℕ) (u v : Mark) (x : ℂ)
    (hx : x ≠ 0 → h ≤ u.freq + v.freq) :
    ((edgeMark h u v).tint x).atPhase t z * z ^ h =
    x * vertexPhase t z u * vertexPhase t z v := by
  by_cases hn : x = 0
  · simp [hn, Slot.atPhase, Mark.tint]
  simp only [edgeMark, Mark.tint, Slot.atPhase, vertexPhase, layer_add]
  rw [mul_assoc (x*_ ) _ (z^h), ← pow_add, Nat.sub_add_cancel (hx hn), pow_add]
  ring

structure Gauge {V : Type} [Fintype V] {A : Type}
    (m : V → Mark) (h : ℕ) (M : Mat V) (pos : A → V × V) : Prop where
  good : Good M
  enough : ∀ a b, M a b ≠ 0 → h ≤ (m a).freq + (m b).freq
  size : ∀ a b, M a b ≠ 0 → 4 * (M a b * conj (M a b)) = 1 + pick (a = b)
  hits : ∀ a b, M a b ≠ 0 → ∃ k, Same a b (pos k).1 (pos k).2

def paintEdge {V A : Type} (m : V → Mark) (h : ℕ) (pos : A → V × V) (k : A) :=
  edgeMark h (m (pos k).1) (m (pos k).2)

def Gauge.paint {m : V → Mark} {h : ℕ} {M : Mat V} {pos : A → V × V}
    (G : Gauge m h M pos) : Painting (paintEdge m h pos) pos where
  chart a b := (edgeMark h (m a) (m b)).tint (M a b)
  symm a b := by rw [G.good.symm a b, edgeMark_comm]
  gram := by
    intro t z hz a c
    have hu := hz.pow h
    let g (a : V) := vertexPhase t z (m a)
    have hg (x) : UnitPhase (g x) := (layer_unit _ _).mul (hz.pow _)
    rw [← (G.good.gauge g hg).gram a c]
    refine sum_congr rfl fun b _ => ?_
    rw [← hu.scale, edgeMark_value _ _ _ _ _ _ (G.enough a b),
      edgeMark_value _ _ _ _ _ _ (G.enough c b)]
  source := by
    intro a b ha
    have hn : M a b ≠ 0 := by
      intro he
      simp [Slot.live, Mark.tint, he] at ha
    obtain ⟨k,hk⟩ := G.hits _ _ hn
    refine ⟨k,M a b,hk,?_,G.size a b hn⟩
    unfold paintEdge
    rcases hk with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    rw [edgeMark_comm]

theorem Gauge.live {m : V → Mark} {h : ℕ} {M : Mat V} {pos : A → V × V}
    (G : Gauge m h M pos) {a b : V} (hab : M a b ≠ 0) : (G.paint.chart a b).live :=
  Mark.tint_live _ hab

end WernerHolevo
