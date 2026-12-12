import Marker.Shift

/-!
# Descent from one more than the number of non-x letters

A mask realizing this degree is forced to have all non-x letters of
the inserted projection on one side of the base marker.
-/

namespace Hughes.Gap
variable {α : Type} {x y z : α} {a s v w l r t : List α} {p q i b n : Nat}
  [DecidableEq α]

theorem zero_other (h : other x v = 0) : v = run x v.length := by
  induction v with
  | nil => rfl
  | cons z v ih =>
    by_cases hz : z=x
    · simp [other,hz] at h
      rw [List.length_cons,run_succ,hz,←ih h]
    · simp [other,hz] at h

/-- A nonempty terminal x-run can supply the last slot. The final
condition prevents a cheaper placement at an earlier occurrence. -/
def Exterior (x y : α) (p q : Nat) (v : List α) : Prop :=
  ∃ a z i, v = a++z::run x (i+1) ∧ z ≠ x ∧ other x a ≤ p ∧
    (z=y → i ≤ q → ∀ c, a ≠ c++run x (p-other x a))

theorem Place.single_edge (hy : y ≠ x) (hz : z ≠ x)
    (h : Place x y p q v w (flank x a z i) (run x b) s t)
    (he : Exact n v (run x p++[y]++run x q) w)
    (hn : other x a+2 = n) (ha : 0 < other x a) :
    Exterior x y p q v := by
  obtain ⟨u,j,e,f,hu,hs,hle,hr⟩ :=
    h.left.swap.marker (a:=a) (x:=z) (b:=run x i) (by simp [flank])
  obtain ⟨hu',hj',hp⟩ := split_run hu.symm
  rw [hu'] at hle
  rw [hj'] at hr
  rw [hr.same,List.append_assoc,List.singleton_append] at hs
  obtain rfl := hs
  have ht := h.right.same
  subst t
  obtain ⟨d,hd⟩ := (hle.concat z).swap.expand
  have hd' := hd.stretch i j.length
  rw [List.append_assoc,List.singleton_append,List.append_assoc,List.singleton_append,hp] at hd'
  have hu₀ : other x a ≤ u.length := by
    have := h.base_bounds he hd' (by
      rw [Nat.add_comm q b]
      exact Expansion.last (x:=x) b q)
    have := hd.bounds
    omega
  have hv : v = a++z::run x (i+b) := by simp [h.input,flank,run_add]
  have hb : 0 < b := by
    by_cases h₀ : b=0
    · subst b
      obtain ⟨k,_,hk',hk₀⟩ := hd'.dual_slots
      have hk₂ : Insert k v (run x p++[y]++run x q) w := by
        simpa [flank,h.input,h.output] using append_base hk₀ (y::run x q)
      have nk : 0 < k := by
        by_cases hc : k=0
        · subst k
          have hz₀ : ∀ {a b c : List α}, Insert 0 a b c → a=[] := by
            intro a b c h
            cases h
            rfl
          have hh := hz₀ hk₂
          simp [hv] at hh
        · omega
      have := he.2.2 _ nk hk₂
      simp [flank,other,hz] at hk'
      omega
    · omega
  refine ⟨a,z,i+b-1,by rw [Nat.sub_add_cancel (by omega : 1 ≤ i+b)]; exact hv,hz,by omega,?_⟩
  intro hzy hi c hc
  subst z
  have hf : a = (c++run x (p-other x a-j.length))++run x j.length := by
    rw [List.append_assoc,←run_add,Nat.sub_add_cancel (by omega : j.length≤p-other x a),←hc]
  have := h.shift_edge hy hle.swap hp he (by omega) hf
  omega

theorem Place.all_left (hy : y ≠ x) (h : Place x y p q v w l r s t)
    (he : Exact (other x v+1) v (run x p++[y]++run x q) w)
    (hv : 2 ≤ other x v) (hr : other x r = 0) :
    Exterior x y p q v := by
  have hh : other x v = other x l := by simp [h.input,other_reverse,hr]
  obtain ⟨a,z,i,rfl,hz⟩ := last_other (by omega : 0 < other x l)
  rw [zero_other hr] at h
  simp [flank,other,hz] at hh
  exact h.single_edge hy hz he (by omega) (by omega)

theorem Exterior.both (hy : y ≠ x) (h : Exterior x y p q v) :
    Attained v (run x p++[y]++run x q) (other x v+1) ∧
    Attained v (run x p++[y]++run x q) (other x v) := by
  obtain ⟨a,z,i,rfl,hz,hp,hg⟩ := h
  have hh : other x (a++z::run x (i+1)) = other x a+1 := by simp [other,hz]
  rw [hh]
  exact ⟨edge_witness (f:=1) hy hz hp hg,
    edge_witness (f:=0) hy hz hp (fun h₀ h₁ => hg h₀ (by omega))⟩

theorem edge_pair (hy : y ≠ x)
    (he : Exact (other x v+1) v (run x p++[y]++run x q) w)
    (hv : 2 ≤ other x v) : Exterior x y p q v ∨ Exterior x y q p v.reverse := by
  obtain ⟨l,r,s,t,h⟩ := place_exists (Weave.from_insert he.2.1).swap
  have hh := (h.base_upper he).2
  rw [h.input,other_append,other_reverse] at hh
  by_cases hr : other x r=0
  · exact Or.inl (h.all_left hy he hv hr)
  have he' : Exact (other x v.reverse+1) v.reverse (run x q++[y]++run x p) w.reverse := by
    simpa [other_reverse] using reverse_exact he
  exact Or.inr (h.flip.all_left hy he' (by rwa [other_reverse]) (by omega))

theorem edge_iff (hy : y ≠ x) (hv : 2 ≤ other x v) :
    Attained v (run x p++[y]++run x q) (other x v+1) ↔
      Exterior x y p q v ∨ Exterior x y q p v.reverse := by
  constructor
  · rintro ⟨w,he⟩
    exact edge_pair hy he hv
  · rintro (hl|hr)
    · exact (hl.both hy).1
    · simpa [other_reverse] using (hr.both hy).1.reverse

theorem exterior (hy : y ≠ x)
    (he : Exact (other x v+1) v (run x p++[y]++run x q) w)
    (hv : 2 ≤ other x v) : Attained v (run x p++[y]++run x q) (other x v) := by
  rcases edge_pair hy he hv with hl|hr
  · exact (hl.both hy).2
  · simpa [other_reverse] using (hr.both hy).2.reverse

end Hughes.Gap
