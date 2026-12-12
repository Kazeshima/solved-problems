import ConvexLarge.Euler
import LocalConvex.Shape

/-! Recoverable labels on a tour. At each state either its whole
queue is fixed, or its next state can be read from the next label. -/
namespace ConvexLarge
open List LocalConvex

variable {V : Type} [DecidableEq V] {Q R F : Queues V}
  {x y z : V} {t u p q : List V} {H X : V → ℕ} {k : ℕ}

def Compatible (H : V → ℕ) (Q R : Queues V) :=
  ∀ v, Q v = R v ∨ ∀ a ∈ Q v, ∀ b ∈ R v, H a=H b → a=b

def Legal (H X : V → ℕ) (k : ℕ) (Q : Queues V) :=
  ∀ a, ∀ b ∈ Q a, X b=H a ∧ X a + H b ≤ 2*H a+k

theorem Compatible.pop (h : Compatible H Q R) (h₁ : Q x = y::t) (h₂ : R x = y::u) :
    Compatible H (Function.update Q x t) (Function.update R x u) := by
  intro v
  by_cases hv : v=x
  · subst v
    rw [Function.update_self,Function.update_self]
    rcases h x with he|hf
    · rw [h₁,h₂] at he
      exact .inl (cons.inj he).2
    exact .inr (fun a ha b hb => hf a (by simp [h₁,ha]) b (by simp [h₂,hb]))
  rw [Function.update_of_ne hv,Function.update_of_ne hv]
  exact h v

theorem Run.rebuild (h : Run Q x p F z) (h' : Run R x q F z)
    (hc : Compatible H Q R) (he : p.map H = q.map H) : Q=R := by
  induction h generalizing R q with
  | stop =>
    cases h' with
    | stop => rfl
    | step => simp at he
  | @step Q F x y z p t head ht ih =>
    cases h' with
    | stop => simp at he
    | @step R _ _ y' _ q u head' ht' =>
      have hh := (cons.inj he).2
      have hy : H y = H y' := by
        have := congrArg (fun l : List ℕ => l.headD (H z)) hh
        simpa only [headD_map,ht.first,ht'.first] using this
      have hyy : y=y' := by
        rcases hc x with e|e
        · rw [head,head'] at e
          exact (cons.inj e).1
        exact e _ (by simp [head]) _ (by simp [head']) hy
      subst y'
      have hi := ih ht' (hc.pop head head') hh
      funext a
      have := congrFun hi a
      by_cases ha : a=x
      · subst a
        simp only [Function.update_self] at this
        rw [head,head',this]
      simpa only [Function.update_of_ne ha] using this

theorem Tour.rebuild (h : Tour Q x p) (h' : Tour R x q) (hc : Compatible H Q R)
    (he : p.map H = q.map H) : Q=R := Run.rebuild h h' hc he

theorem Legal.pop (h : Legal H X k Q) (he : Q x = y::t) :
    Legal H X k (Function.update Q x t) := by
  intro u v hv
  apply h
  by_cases hu : u=x
  · subst u
    rw [Function.update_self] at hv
    simp [he,hv]
  rwa [Function.update_of_ne hu] at hv

end ConvexLarge
