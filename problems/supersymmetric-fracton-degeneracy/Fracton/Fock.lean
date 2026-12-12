import Fracton.Grid
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Data.Fintype.Option

/-!
Existence of a full physical CAR representation with the two operators in
each pair mutually adjoint. Adjoining one label doubles the Hilbert space.
-/

noncomputable section
namespace Fracton
open Module LinearMap

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

def Mode.AdjointPair (m : Mode V) : Prop :=
  ∀ x y, inner (𝕜 := ℂ) (m.c x) y = inner (𝕜 := ℂ) x (m.d y)

theorem Mode.AdjointPair.eq [FiniteDimensional ℂ V] {m : Mode V} (h : m.AdjointPair) :
    adjoint m.c = m.d := by
  apply LinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  rw [adjoint_inner_right,h]

namespace Occupation

abbrev Two (V : Type) := WithLp 2 (V × V)

private theorem eq_pair {x y : Two V} (h : x.fst = y.fst) (k : x.snd = y.snd) : x = y :=
  (WithLp.linearEquiv 2 ℂ (V × V)).injective (Prod.ext h k)

private def make (f : Op (V × V)) : Op (Two V) :=
  (WithLp.linearEquiv 2 ℂ (V × V)).symm.conj f

private def c₀ : Op (Two V) := make create
private def d₀ : Op (Two V) := make ((LinearMap.inl ℂ V V).comp (LinearMap.snd ℂ V V))
private def lift (f : Op V) : Op (Two V) := make (liftOdd f)

@[simp] private theorem c₀_fst (x : Two V) : (c₀ x).fst = 0 := rfl
@[simp] private theorem c₀_snd (x : Two V) : (c₀ x).snd = x.fst := rfl
@[simp] private theorem d₀_fst (x : Two V) : (d₀ x).fst = x.snd := rfl
@[simp] private theorem d₀_snd (x : Two V) : (d₀ x).snd = 0 := rfl
@[simp] private theorem lift_fst (f : Op V) (x : Two V) : (lift f x).fst = f x.fst := rfl
@[simp] private theorem lift_snd (f : Op V) (x : Two V) : (lift f x).snd = -f x.snd := rfl

private def front : Mode (Two V) where
  c := c₀
  d := d₀
  cc := by intro x; apply eq_pair <;> simp
  dd := by intro x; apply eq_pair <;> simp
  dc := by intro x; apply eq_pair <;> simp

private def tail (m : Mode V) : Mode (Two V) where
  c := lift m.c
  d := lift m.d
  cc := by intro x; apply eq_pair <;> simp [m.cc]
  dd := by intro x; apply eq_pair <;> simp [m.dd]
  dc := by intro x; apply eq_pair <;> simp [m.dc]

private theorem front_pair : (front (V := V)).AdjointPair := by
  intro x y
  simp [front]

private theorem tail_pair {m : Mode V} (h : m.AdjointPair) : (tail m).AdjointPair := by
  intro x y
  simp [tail,h x.fst y.fst,h x.snd y.snd]

private theorem front_avoids (a : Op V) : front.Avoids (lift a) := by
  constructor <;> intro x <;> apply eq_pair <;> simp [front]

private theorem tail_anti {a b : Op V} (h : Anti a b) : Anti (lift a) (lift b) := by
  intro x
  apply eq_pair <;> simp [h x.fst,h x.snd]

private theorem separate {m p : Mode V} (h : m.Separate p) : (tail m).Separate (tail p) :=
  ⟨⟨tail_anti h.c.c,tail_anti h.c.d⟩,⟨tail_anti h.d.c,tail_anti h.d.d⟩⟩

end Occupation

structure Fock (I : Type) [Fintype I] where
  H : Type
  [norm : NormedAddCommGroup H]
  [ip : InnerProductSpace ℂ H]
  [finite : FiniteDimensional ℂ H]
  mode : I → Mode H
  orthogonal : Pairwise fun i j => (mode i).Separate (mode j)
  dual : ∀ i, (mode i).AdjointPair
  full : size H = 2^Fintype.card I

attribute [instance] Fock.norm Fock.ip Fock.finite

namespace Fock
open Occupation
variable {I J : Type} [Fintype I] [Fintype J]

private def empty : Fock PEmpty where
  H := ℂ
  mode := PEmpty.elim
  orthogonal := by intro i; exact PEmpty.elim i
  dual := fun i => PEmpty.elim i
  full := by simp [size]

private def relabel (O : Fock I) (e : I ≃ J) : Fock J where
  H := O.H
  mode := fun j => O.mode (e.symm j)
  orthogonal := fun _ _ h => O.orthogonal (fun he => h (e.symm.injective he))
  dual := fun j => O.dual _
  full := by rw [← Fintype.card_congr e]; exact O.full

private def enlarge (O : Fock I) : Fock (Option I) where
  H := Two O.H
  mode := fun i => match i with
    | none => front
    | some j => tail (O.mode j)
  orthogonal := by
    rintro (_|i) (_|j) h
    · exact (h rfl).elim
    · exact ⟨front_avoids _,front_avoids _⟩
    · exact Mode.Separate.symm ⟨front_avoids _,front_avoids _⟩
    · exact separate (O.orthogonal (fun e => h (congrArg some e)))
  dual := by
    rintro (_|i)
    · exact front_pair
    · exact tail_pair (O.dual i)
  full := by
    have he : size (Two O.H) = size (O.H × O.H) :=
      congrArg Nat.cast (WithLp.linearEquiv 2 ℂ (O.H × O.H)).finrank_eq
    rw [he,size_prod,O.full,Fintype.card_option,pow_succ]
    ring

theorem exists_fock (I : Type) [Fintype I] : Nonempty (Fock I) := by
  exact Fintype.induction_empty_option (P := fun J _ => Nonempty (Fock J))
    (fun A _ _ e h => by
      letI : Fintype A := Fintype.ofEquiv _ e.symm
      exact h.map (fun O => relabel O e)) ⟨empty⟩
    (fun _ _ h => h.map enlarge) I

abbrev Sites (I : Type) (n : ℕ) := Fin (n+1) × I

variable {n : ℕ} (O : Fock (Sites I n ⊕ Sites I n))

def frame : Frame O.H I n where
  C := fun i u => O.mode (Sum.inl (i,u))
  D := fun i u => O.mode (Sum.inr (i,u))
  cc := by
    intro i j u v h
    apply O.orthogonal
    simp
    tauto
  dd := by
    intro i j u v h
    apply O.orthogonal
    simp
    tauto
  cd := fun _ _ _ _ => O.orthogonal (by simp)

theorem frame_full : O.frame.Full := by
  unfold Frame.Full
  rw [O.full,Fintype.card_sum]
  simp only [Sites,Fintype.card_prod,Fintype.card_fin]
  rw [← two_mul,pow_mul,pow_mul]
  norm_num

theorem frame_c (i : Fin (n+1)) (u : I) : adjoint (O.frame.C i u).c = (O.frame.C i u).d :=
  (O.dual _).eq

theorem frame_d (i : Fin (n+1)) (u : I) : adjoint (O.frame.D i u).c = (O.frame.D i u).d :=
  (O.dual _).eq

end Fock
end Fracton
