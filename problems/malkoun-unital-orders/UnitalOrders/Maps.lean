import UnitalOrders.Free
import SingularTrace.Target

/-! # Real trace adjoints of elementary maps -/

open Matrix TraceSchur
open scoped Matrix ComplexOrder

namespace UnitalOrders
namespace Lift
open Free SingularTrace
structure Leg where
  s : ℤ
  l : Free
  r : Free

def applyLegs : List Leg → Free → Free
  | [], _ => 0
  | h :: t, z => h.s • (h.l * z * h.r) + applyLegs t z

structure Square where
  w : ℕ
  d : ℤ
  terms : List Leg

def Square.test (p : Square) := p.d • vy + applyLegs p.terms vx

structure Pair where
  x : Free
  y : Free

instance : Add Pair := ⟨fun p q => ⟨p.x + q.x, p.y + q.y⟩⟩
instance : Zero Pair := ⟨⟨0,0⟩⟩
instance : SMul ℤ Pair := ⟨fun s p => ⟨s • p.x,s • p.y⟩⟩

def contribution (a : Free) (p : Square) : Pair :=
  let z := a * p.test
  (p.w : ℤ) • (⟨applyLegs p.terms z,p.d • z⟩ : Pair)

def combine (a : Free) : List Square → Pair
  | [] => 0
  | p :: t => contribution a p + combine a t

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (g : Inputs ι)

def Valid (u : List Leg) :=
  ∀ t ∈ u, (read g t.l).IsHermitian ∧ (read g t.r).IsHermitian

def pairing (p : Pair) : ℝ := tr (g.x * read g p.x) + tr (g.y * read g p.y)

theorem pairing_add (p q : Pair) : pairing g (p+q) = pairing g p + pairing g q := by
  change tr (g.x * read g (p.x + q.x)) + tr (g.y * read g (p.y + q.y)) = _
  rw [read_add,read_add,mul_add,mul_add,tr_add,tr_add]
  unfold pairing
  ring

theorem pairing_smul (n : ℤ) (p : Pair) : pairing g (n • p) = (n:ℝ) * pairing g p := by
  change tr (g.x * read g (n • p.x)) + tr (g.y * read g (n • p.y)) = _
  rw [read_smul,read_smul,mul_smul_comm,mul_smul_comm,tr_int,tr_int,pairing,mul_add]

omit [DecidableEq ι] in
theorem turn {L R X : Mat ι} (l : L.IsHermitian) (r : R.IsHermitian) (x : X.IsHermitian)
    (Z : Mat ι) : tr (X * (L * Z * R)) = tr ((L * X * R)ᴴ * Z) := by
  rw [conjTranspose_mul,conjTranspose_mul,l.eq,r.eq,x.eq,← mul_assoc,tr_rot _ R]
  simp only [mul_assoc]

theorem adjoint {t : List Leg} (v : Valid g t) (hx : g.x.IsHermitian) (z : Free) :
    tr (g.x * read g (applyLegs t z)) = tr ((read g (applyLegs t vx))ᴴ * read g z) := by
  induction t with
  | nil => simp [applyLegs]
  | cons h t ih =>
    obtain ⟨l,r⟩ := v h (by simp)
    have vt : Valid g t := fun k hk => v k (List.mem_cons_of_mem _ hk)
    simp only [applyLegs,read_add,read_smul,read_mul,read_x,mul_add,conjTranspose_add,
      add_mul,conjTranspose_smul,mul_smul_comm,smul_mul_assoc,star_trivial,tr_add,tr_int,
      turn l r hx,ih vt]

theorem contribution_nonneg {a : Free} (ha : (read g a).PosSemidef)
    (hx : g.x.IsHermitian) (hy : g.y.IsHermitian) (p : Square) (v : Valid g p.terms) :
    0 ≤ pairing g (contribution a p) := by
  unfold contribution
  rw [pairing_smul]
  apply mul_nonneg (by positivity)
  change 0 ≤ tr (g.x * read g (applyLegs p.terms (a * p.test))) +
    tr (g.y * read g (p.d • (a * p.test)))
  rw [adjoint g v hx,read_smul,mul_smul_comm,tr_int,read_mul]
  have h := tr_weighted ha (read g p.test)
  rw [← mul_assoc,tr_rot] at h
  conv_rhs at h =>
    arg 1
    lhs
    rw [Square.test,read_add,read_smul,read_y,conjTranspose_add,
      conjTranspose_smul,star_trivial,hy.eq]
  rwa [add_mul,smul_mul_assoc,tr_add,tr_int,add_comm] at h

theorem combine_nonneg {a : Free} (ha : (read g a).PosSemidef)
    (hx : g.x.IsHermitian) (hy : g.y.IsHermitian) (l : List Square)
    (v : ∀ p ∈ l, Valid g p.terms) :
    0 ≤ pairing g (combine a l) := by
  induction l with
  | nil =>
    change 0 ≤ tr (g.x * read g 0) + tr (g.y * read g 0)
    simp [tr]
  | cons h t ih =>
    rw [combine,pairing_add]
    exact add_nonneg (contribution_nonneg g ha hx hy h (v h (by simp)))
      (ih fun p hp => v p (List.mem_cons_of_mem _ hp))

end

end Lift

end UnitalOrders
