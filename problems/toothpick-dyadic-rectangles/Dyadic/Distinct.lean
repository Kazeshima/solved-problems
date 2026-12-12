import Dyadic.Tiling

namespace Sieve

variable {c : Bool} {r i j : ℕ} {u v : List Dir} {x y : ℤ} {d e : Dir}

theorem unique_segment {i j : ℕ} {t : ℤ} (a : 2^i ≤ t ∧ t < 2*2^i)
    (b : 2^j ≤ t ∧ t < 2*2^j) : i = j := by
  by_cases h : i < j
  · have := scale_bound h
    omega
  · by_cases g : j < i
    · have := scale_bound g
      omega
    · omega

/-- Distinct labels cannot share even a unit cell. -/
theorem tile_distinct (ha : u.length+i < r) (hb : v.length+j < r)
    (a : (locate c r u d i).Has x y) (b : (locate c r v e j).Has x y) :
    u = v ∧ d = e ∧ i = j := by
  induction r generalizing u v c x y with
  | zero => omega
  | succ r ih =>
    cases u <;> cases v <;> simp only [List.length_nil, List.length_cons] at ha hb
    case nil.nil =>
      have aa := a.monotone (locate_strip d (by omega))
      have bb := b.monotone (locate_strip e (by omega))
      obtain rfl := strips_disjoint aa bb
      exact ⟨rfl,rfl,unique_segment ((part_has aa _).mp a) ((part_has aa _).mp b)⟩
    case nil.cons z v =>
      have aa := a.monotone (locate_strip d (by omega))
      have bb := b.monotone (locate_child z e (by omega))
      exact (mixed_disjoint aa bb).elim
    case cons.nil w u =>
      have aa := a.monotone (locate_child w d (by omega))
      have bb := b.monotone (locate_strip e (by omega))
      exact (mixed_disjoint bb aa).elim
    case cons.cons w u z v =>
      have aa := a.monotone (locate_child w d (by omega))
      have bb := b.monotone (locate_child z e (by omega))
      obtain rfl := children_disjoint aa bb
      rw [locate, Nat.add_sub_cancel, chart_has] at a b
      obtain ⟨rfl,rfl,rfl⟩ := ih (by omega) (by omega) a b
      exact ⟨rfl,rfl,rfl⟩

theorem locate_inj (ha : u.length+i < r) (hb : v.length+j < r)
    (h : locate c r u d i = locate c r v e j) : u = v ∧ d = e ∧ i = j := by
  have hp := (locate_spec c d ha).1.proper
  unfold Box.Proper at hp
  have hm : (locate c r u d i).Has (locate c r u d i).l (locate c r u d i).b :=
    ⟨le_rfl, hp.1, le_rfl, hp.2⟩
  apply tile_distinct ha hb hm
  rwa [← h]

theorem tile_exact {a : Box} :
    (Face (time c (2^r)) a ∧ a.Fits (region c (2^r))) ↔
      ∃ (u : List Dir) (d : Dir) (i : ℕ), u.length+i < r ∧ locate c r u d i = a := by
  constructor
  · rintro ⟨f,g⟩
    have hm : a.Has a.l a.b := ⟨le_rfl, f.proper.1, le_rfl, f.proper.2⟩
    obtain ⟨u,d,i,hv,ht⟩ := tile_cover (hm.monotone g)
    exact ⟨u,d,i,hv,Face.unique (locate_spec c d hv).1 f ht hm⟩
  · rintro ⟨u,d,i,hv,rfl⟩
    exact locate_spec c d hv

end Sieve
