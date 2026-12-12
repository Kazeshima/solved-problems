import Fracton.Row
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
Arbitrary linear combinations of edge creation operators.
A right inverse on selected rows supplies anticommuting duals for precisely those rows.
-/

noncomputable section
namespace Fracton

variable {V I J : Type} [AddCommGroup V] [Module ℂ V] [Fintype I] [Fintype J] {n : ℕ}

theorem Anti.nil {a : Op V} (h : Anti a a) (x : V) : a (a x) = 0 := by
  have he : (2 : ℂ) • a (a x) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp (h x)
  exact (smul_eq_zero.mp he).resolve_left (by norm_num)

def combine (w : I → ℂ) (a : I → Op V) : Op V := ∑ i, w i • a i

theorem Anti.combine {a : I → Op V} {x : Op V} (h : ∀ i, Anti (a i) x) (w : I → ℂ) :
    Anti (Fracton.combine w a) x := Anti.sum _ _ (fun i _ => (h i).smul _)

theorem Anti.two_combinations {a : I → Op V} {b : J → Op V} (h : ∀ i j, Anti (a i) (b j))
    (w : I → ℂ) (u : J → ℂ) : Anti (Fracton.combine w a) (Fracton.combine u b) :=
  Anti.combine (fun i => (Anti.combine (fun j => (h i j).symm) _).symm) _

/-- Two families of independent modes at each lattice site.
The data need not be orthonormal. The mixed CAR alone are sufficient. -/
structure Frame (V I : Type) [AddCommGroup V] [Module ℂ V] (n : ℕ) where
  C : Fin (n+1) → I → Mode V
  D : Fin (n+1) → I → Mode V
  cc : ∀ {i j u v}, i ≠ j ∨ u ≠ v → (C i u).Separate (C j v)
  dd : ∀ {i j u v}, i ≠ j ∨ u ≠ v → (D i u).Separate (D j v)
  cd : ∀ i u j v, (C i u).Separate (D j v)

namespace Frame
variable (F : Frame V I n) (M N : Matrix I I ℂ)

def vertex (i : Fin (n+1)) (u : I) := (F.C i u).c

def edge (i : Fin (n+1)) (u : I) := combine (M u) (fun v => (F.D i v).c)

def dual (i : Fin (n+1)) (u : I) := combine (fun v => N v u) (fun v => (F.D i v).d)

omit [Fintype I] in
theorem vertex_anti (i j : Fin (n+1)) (u v : I) : Anti (F.vertex i u) (F.vertex j v) := by
  by_cases hi : i = j
  · subst j
    by_cases hu : u = v
    · subst v; exact Anti.self (F.C i u).cc
    · exact (F.cc (Or.inr hu)).c.c.symm
  · exact (F.cc (Or.inl hi)).c.c.symm

theorem edge_anti (i j : Fin (n+1)) (u v : I) : Anti (F.edge M i u) (F.edge M j v) := by
  apply Anti.two_combinations
  intro x y
  by_cases hi : i = j
  · subst j
    by_cases hu : x = y
    · subst y; exact Anti.self (F.D i x).cc
    · exact (F.dd (Or.inr hu)).c.c.symm
  · exact (F.dd (Or.inl hi)).c.c.symm

theorem dual_anti (i j : Fin (n+1)) (u v : I) : Anti (F.dual N i u) (F.dual N j v) := by
  apply Anti.two_combinations
  intro x y
  by_cases hi : i = j
  · subst j
    by_cases hu : x = y
    · subst y; exact Anti.self (F.D i x).dd
    · exact (F.dd (Or.inr hu)).d.d.symm
  · exact (F.dd (Or.inl hi)).d.d.symm

theorem edge_avoids (i j : Fin (n+1)) (u v : I) : (F.C i u).Avoids (F.edge M j v) :=
  ⟨Anti.combine (fun k => (F.cd i u j k).c.c) _, Anti.combine (fun k => (F.cd i u j k).c.d) _⟩

theorem dual_avoids (i j : Fin (n+1)) (u v : I) : (F.C i u).Avoids (F.dual N j v) :=
  ⟨Anti.combine (fun k => (F.cd i u j k).d.c) _, Anti.combine (fun k => (F.cd i u j k).d.d) _⟩

theorem contraction (i : Fin (n+1)) (u v : I) (x : V) :
    (F.D i v).d (F.edge M i u x) + F.edge M i u ((F.D i v).d x) = M u v • x := by
  classical
  unfold edge combine
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,← Finset.sum_add_distrib]
  rw [Finset.sum_eq_single v]
  · rw [← smul_add,(F.D i v).dc]
  · intro j _ hj
    rw [← smul_add,(F.dd (Or.inr hj)).d.c]
    simp
  · simp

theorem pairing (i : Fin (n+1)) (u v : I) (x : V) :
    F.dual N i v (F.edge M i u x) + F.edge M i u (F.dual N i v x) = (M*N) u v • x := by
  unfold dual combine
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,← Finset.sum_add_distrib]
  rw [Matrix.mul_apply,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro j _
  rw [← smul_add,F.contraction,smul_smul,mul_comm]

theorem mixed_anti {i j : Fin (n+1)} {u v : I} (h : i ≠ j ∨ (M*N) u v = 0) :
    Anti (F.dual N j v) (F.edge M i u) := by
  by_cases hi : i = j
  · subst j
    intro x
    have e := F.pairing M N i u v x
    rw [h.resolve_left (by simp),zero_smul] at e
    exact eq_neg_of_add_eq_zero_left e
  · exact Anti.two_combinations (fun _ _ => (F.dd (Or.inl hi)).d.c) _ _

def adjusted (i : Fin (n+1)) (u : I) (h : (M*N) u u = 1) : Mode V where
  c := F.edge M i u
  d := F.dual N i u
  cc := (F.edge_anti M i i u u).nil
  dd := (F.dual_anti N i i u u).nil
  dc := by intro x; rw [F.pairing,h,one_smul]

theorem adjusted_vertex (i j : Fin (n+1)) (u v : I) (hv : (M*N) v v = 1) :
    (F.C i u).Separate (F.adjusted M N j v hv) :=
  ⟨F.edge_avoids _ _ _ _ _,F.dual_avoids _ _ _ _ _⟩

theorem adjusted_sep {i j : Fin (n+1)} {u v : I} {hu : (M*N) u u = 1} {hv : (M*N) v v = 1}
    (h : i ≠ j ∨ (M*N) u v = 0 ∧ (M*N) v u = 0) :
    (F.adjusted M N i u hu).Separate (F.adjusted M N j v hv) := by
  refine ⟨⟨F.edge_anti M j i v u, ?_⟩,⟨?_,F.dual_anti N j i v u⟩⟩
  · exact (F.mixed_anti M N (h.imp Ne.symm And.right)).symm
  · exact F.mixed_anti M N (h.imp id And.left)

end Frame
end Fracton
