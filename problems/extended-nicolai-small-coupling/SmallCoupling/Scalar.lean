import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The five signed endpoint traces, transfer step and scalar recurrences. -/

noncomputable section
namespace SmallCoupling.Graded
open Module LinearMap Submodule


/-- Weighted open-chain profile. R and T refer to the target of an endpoint map. -/
structure Data where
  F : ℂ
  R : ℂ
  K : ℂ
  I : ℂ
  T : ℂ

namespace Data

def next (z : ℂ) (d : Data) : Data :=
  let r := -(1+z)*d.F + (z-1)*d.R
  ⟨(1+z)*d.R, r, r + z*(d.T+d.I), -z*d.F - d.T - d.K,
    d.F + (1-z)*d.R - d.K + z*d.I⟩

def close (z : ℂ) (d : Data) := (1+z)*(d.F-d.T)

def init : Data := ⟨0,-1,-1,-1,0⟩

def state (z : ℂ) : ℕ → Data
  | 0 => init
  | n+1 => next z (state z n)

def scale (c : ℂ) (d : Data) : Data := ⟨c*d.F,c*d.R,c*d.K,c*d.I,c*d.T⟩

theorem next_scale (c z : ℂ) (d : Data) :
    next z (scale c d) = scale c (next z d) := by
  simp only [scale,next]
  congr 1 <;> ring

theorem close_scale (c z : ℂ) (d : Data) :
    close z (scale c d) = c * close z d := by
  simp only [close,scale]
  ring

def mainTerm (z : ℂ) (d : Data) := 2*(1+z)*d.F + (1-z)*d.R

def error (z : ℂ) (d : Data) := close z d - mainTerm z d

theorem quadratic_step (z : ℂ) (d : Data) :
    mainTerm z (next z (next z d)) =
      (z-1)*mainTerm z (next z d) - (1+z)^2*mainTerm z d := by
  simp only [next,mainTerm]
  ring

theorem cubic_step (z : ℂ) (d : Data) :
    error z (next z (next z (next z d))) =
      -3*z*error z (next z d) + z*(1-z)*error z d := by
  simp only [error,close,mainTerm,next]
  ring

theorem error0 (z : ℂ) : error z init = 1-z := by simp [error,close,mainTerm,init]
theorem error1 (z : ℂ) : error z (next z init) = 4*z := by
  simp only [error,close,mainTerm,next,init]
  ring
theorem error2 (z : ℂ) : error z (next z (next z init)) = 4*z*(z-1) := by
  simp only [error,close,mainTerm,next,init]
  ring

end Data
end SmallCoupling.Graded
