import ConvexLarge.Queues

/-! Conservation, termination and the last-exit argument for Euler tours. -/
namespace ConvexLarge
open List
variable {V : Type} [DecidableEq V] [Fintype V] {Q R : Queues V}
  {x y z : V} {t p : List V}

theorem Run.conserve (h : Run Q x p R z) (v : V) :
    incoming Q v + (if x=v then 1 else 0) + (R v).length =
    incoming R v + (if z=v then 1 else 0) + (Q v).length := by
  induction h with
  | stop => rfl
  | @step Q R x y z p t head _ ih =>
    rw [incoming_update head]
    by_cases he : x=v
    · subst v
      rw [head,length_cons,if_pos rfl]
      rw [Function.update_self] at ih
      omega
    rw [Function.update_of_ne (Ne.symm he)] at ih
    rwa [if_neg he,Nat.add_zero]

theorem closed (h : Run Q x p R z) (hq : Balanced Q) (hz : R z = []) :
    z=x ∧ Balanced R := by
  have he : z=x := by
    have hh := h.conserve z
    rw [hq z,hz,length_nil] at hh
    by_contra hn
    simp [Ne.symm hn] at hh
  subst z
  refine ⟨rfl,fun v => ?_⟩
  have hh := h.conserve v
  rw [hq] at hh
  omega

def Drains (Q : Queues V) (x : V) (depth : V → ℕ) :=
  ∀ u, u ≠ x → ∃ t v, Q u=t++[v] ∧ depth v < depth u

theorem residual_empty (hr : Balanced R) (hx : R x=[])
    (hs : ∀ v, R v <:+ Q v) {depth : V → ℕ} (hd : Drains Q x depth) :
    R = fun _ => [] := by
  funext u
  suffices hh : ∀ n : ℕ, ∀ v, depth v ≤ n → R v=[] from hh _ _ le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro v hv
    by_contra hn
    obtain ⟨t,w,he,hw⟩ := hd v (by rintro rfl; contradiction)
    have hmem : w ∈ R v := by
      have hh := (hs v).getLast hn
      simp only [he,getLast_append_singleton] at hh
      rw [← hh]
      exact getLast_mem hn
    have hpos := count_pos_iff.mpr hmem
    have hle : (R v).count w ≤ incoming R w :=
      Finset.single_le_sum (f:=fun a => (R a).count w)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
    rw [hr w,ih (depth w) (by omega) w le_rfl,length_nil] at hle
    omega

theorem euler (h : Balanced Q) {depth : V → ℕ} (hd : Drains Q x depth) :
    ∃ p, Tour Q x p := by
  obtain ⟨p,R,z,hr,he⟩ := run_max Q x
  obtain ⟨rfl,hb⟩ := closed hr h he
  rw [residual_empty hb he (fun v => hr.rest v) hd] at hr
  exact ⟨p,hr⟩

end ConvexLarge
