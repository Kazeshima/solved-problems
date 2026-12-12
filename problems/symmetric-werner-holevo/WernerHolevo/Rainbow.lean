import WernerHolevo.Insert

noncomputable section
namespace WernerHolevo
open scoped ComplexConjugate BigOperators
open Finset

namespace Route

variable {X : Type} (R : Route X) (e : Fin R.k)

def split : Route (Option X) where
  hole b := some (R.hole b)
  k := R.k+1
  hk := Nat.le_trans R.hk (Nat.le_succ _)
  path := Cut.insert e R.path
  rest := R.rest.map some

theorem split_full [Fintype X] (h : R.Full) : (R.split e).Full where
  amount := by
    have := h.amount
    change 2 + (R.k+1) + Fintype.card R.rest.Y = _
    rw [Fintype.card_option]
    omega
  spreads := by
    rintro (_|x)
    · exact Or.inr (Or.inl ⟨Cut.fresh e,Cut.at_fresh e _⟩)
    rcases h.spreads x with ⟨i,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩
    · exact Or.inl ⟨i,rfl⟩
    · exact Or.inr (Or.inl ⟨Cut.place e i,Cut.at_place e _ _⟩)
    exact Or.inr (Or.inr ⟨i,rfl⟩)

def left := R.path e

def right := R.path (finRotate R.k e)

def touched (x : X) := R.left e = x ∨ R.right e = x

theorem split_pole {x : X} (h : R.touched e x) : (R.split e).link none (some x) := by
  rcases h with rfl|rfl
  · exact Or.inl (Or.inl (Cut.near_left e R.path))
  exact Or.inl (Or.inl (Cut.near_right e R.path))

theorem split_edge {x y : X} (h : R.edge x y) :
    Same x y (R.left e) (R.right e) ∨ (R.split e).edge (some x) (some y) := by
  rcases h with h|⟨i,j,hij,rfl,rfl⟩
  · rcases Cut.preserve e h with k|k
    · exact Or.inl k
    exact Or.inr (Or.inl k)
  exact Or.inr (Or.inr ⟨i,j,hij,rfl,rfl⟩)

theorem split_link {x y : X} (h : R.link x y) :
    Same x y (R.left e) (R.right e) ∨ (R.split e).link (some x) (some y) := by
  rcases h with h|h
  · exact (R.split_edge e h).imp_right Or.inl
  rcases R.split_edge e h with (⟨k,l⟩|⟨k,l⟩)|k
  · exact Or.inl (Or.inr ⟨l,k⟩)
  · exact Or.inl (Or.inl ⟨l,k⟩)
  exact Or.inr (Or.inr k)

end Route

variable {I : Type} [Fintype I] {R : I → Route (Points I)}

def Rainbow (R : I → Route (Points I)) (e : ∀ i, Fin (R i).k) :=
  ∀ x, ∃ i, (R i).touched (e i) x

theorem Schedule.promote (h : Schedule R) (e : ∀ i, Fin (R i).k) (hr : Rainbow R e) :
    ∃ f, SchedulePlus (fun i => (R i).split (e i)) f := by
  let g : Points I → Points I :=
    fun p => if p.2 then (R p.1).right (e p.1) else (R p.1).left (e p.1)
  have hg : Function.Bijective g := by
    apply (Fintype.bijective_iff_surjective_and_card _).mpr
    refine ⟨fun x => ?_,rfl⟩
    obtain ⟨i,hx|hx⟩ := hr x
    · exact ⟨(i,false),hx⟩
    exact ⟨(i,true),hx⟩
  refine ⟨Equiv.ofBijective g hg,fun i => (R i).split_full (e i) (h.full i),?_,?_,?_⟩
  · intro i b
    exact congrArg some (h.hole i b)
  · intro x
    obtain ⟨i,hi⟩ := hr x
    exact ⟨i,(R i).split_pole (e i) hi⟩
  intro x y hxy
  obtain ⟨i,hi⟩ := h.all x y hxy
  rcases (R i).split_link (e i) hi with (⟨k,l⟩|⟨k,l⟩)|k
  · exact Or.inl ⟨i,false,true,by decide,k.symm,l.symm⟩
  · exact Or.inl ⟨i,true,false,by decide,k.symm,l.symm⟩
  exact Or.inr ⟨i,k⟩

end WernerHolevo
