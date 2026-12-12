import Ising.Replicas

/-!
Peeling an edge from a disagreement cluster. The two positive terms in
addition to the constant b are the even and odd nonempty bond weights.
-/
noncomputable section
namespace Ising.Data

variable {V A : Type*} (G : Data V A)

private theorem local_expand (b : S) (x y u v : Bool) (h : x ≠ y ∨ u ≠ v) :
    2 * ((if x = u then 1 else b) * (if y = v then 1 else b)) =
      (b+b) + (1-b)^2 * (dis x y)^2 * (dis u v)^2 + (1-b^2) * dis x y * dis u v := by
  cases x <;> cases y <;> cases u <;> cases v <;> simp [dis,sign] at h ⊢ <;> ring

private theorem local_skew (b : S) (x y u v : Bool) :
    ((if x = u then 1 else b) - (if y = v then 1 else b)) =
      (1-b) * (dis x y * agr u v + dis u v * agr x y) := by
  cases x <;> cases y <;> cases u <;> cases v <;> simp [dis,agr,sign]

private theorem mark_skew (x y : Bool) : sign x - sign y = 2 * dis x y := by
  cases x <;> cases y <;> simp [dis,sign] <;> ring

variable [DecidableEq V] [Fintype V] [DecidableEq A] {F : Finset A} {a : A}

theorem pair_peel (ha : a ∉ F) (L : List V) (v : V)
    (htouch : G.left a ∈ L ∨ G.right a ∈ L) :
    2 * G.pair (insert a F) L v =
      c (G.b a + G.b a) * G.pair F L v +
      c ((1-G.b a)^2) * G.pair F (G.left a :: G.left a :: G.right a :: G.right a :: L) v +
      c (1-G.b a^2) * G.pair F (G.left a :: G.right a :: L) v := by
  simp only [pair, Finset.mul_sum, ← Finset.sum_add_distrib, weight_insert ha,
    map_add, map_pow, map_sub, map_one, marks_cons]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
  by_cases h : σ (G.left a) ≠ τ (G.left a) ∨ σ (G.right a) ≠ τ (G.right a)
  · unfold edge
    linear_combination G.weight F σ * G.weight F τ * marks L σ τ * agr (σ v) (τ v) *
      local_expand (c (G.b a)) (σ (G.left a)) (τ (G.left a)) (σ (G.right a)) (τ (G.right a)) h
  · push_neg at h
    have hm : marks L σ τ = 0 := htouch.elim
      (fun hl => marks_consistent hl σ τ h.1) (fun hr => marks_consistent hr σ τ h.2)
    rw [hm]; ring

/-- Antisymmetrizing the two copies turns a finite edge increment into
two disagreement pairs, each with a single agreement mark. -/
theorem insert_cross (ha : a ∉ F) (x : V) :
    G.M (insert a F) x * G.Z F - G.M F x * G.Z (insert a F) =
      c (1-G.b a) * (G.pair F [x,G.left a] (G.right a) +
        G.pair F [x,G.right a] (G.left a)) := by
  apply mul_left_cancel₀ two_ne
  rw [two_mul (_ - _)]
  conv =>
    lhs; arg 2
    rw [mul_comm (G.M (insert a F) x), mul_comm (G.M F x)]
  simp only [M, Z, Finset.sum_mul, Finset.mul_sum, pair, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib, weight_insert ha, marks_cons, marks_nil,
    map_sub, map_one]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
  have h : G.edge a σ - G.edge a τ =
      (1-c (G.b a)) * (dis (σ (G.left a)) (τ (G.left a)) *
        agr (σ (G.right a)) (τ (G.right a)) +
        dis (σ (G.right a)) (τ (G.right a)) * agr (σ (G.left a)) (τ (G.left a))) :=
    local_skew _ _ _ _ _
  linear_combination
    G.weight F σ * G.weight F τ * (G.edge a σ - G.edge a τ) * mark_skew (σ x) (τ x) +
    2 * G.weight F σ * G.weight F τ * dis (σ x) (τ x) * h

theorem g_step (ha : a ∉ F) (x : V) :
    G.g (insert a F) x - G.g F x =
      c (1-G.b a) * ((G.pair F [x,G.left a] (G.right a) +
        G.pair F [x,G.right a] (G.left a)) *
        (s⁻¹ * (G.Z F)⁻¹ * (G.Z (insert a F))⁻¹)) := by
  rw [← mul_assoc, ← G.insert_cross ha]
  unfold g
  calc
    _ = (G.Z (insert a F))⁻¹ * (G.M (insert a F) x * s⁻¹) * (G.Z F * (G.Z F)⁻¹)
        - (G.Z F)⁻¹ * (G.M F x * s⁻¹) * (G.Z (insert a F) * (G.Z (insert a F))⁻¹) := by
          rw [Z_inv,Z_inv,mul_one,mul_one]
    _ = _ := by ring

end Ising.Data
