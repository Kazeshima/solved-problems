import Transition.Edges

/-!
# An explicit estimate for the largest degree

The maximum equals the score or the score plus one. The score uses
only counts of letters in prefixes and suffixes of the other word.
-/

namespace Hughes.Gap.Transition
variable {α : Type} {x y z : α} {a b d e f g i j k l n p q : Nat}
  {A B C D L R S T V W : List α} {m r : Mask α}

variable {side : Bool} [DecidableEq α]

def cutScore (side : Bool) (x y : α) (p q : Nat) (L R : List α) :=
  if other x L=0 ∨ other y R=0 then 0 else
    min (p+fee side) (other x L) + min (q+fee side) (other y R) - fee side

def scan (side : Bool) (x y : α) (p q : Nat) (L : List α) : List α → Nat
  | [] => cutScore side x y p q L []
  | z::R => max (cutScore side x y p q L (z::R)) (scan side x y p q (L++[z]) R)

private theorem split_max : k≤max i j ↔ k≤i ∨ k≤j := by omega

theorem le_scan :
    k ≤ scan side x y p q L V ↔
      ∃ A B, V=A++B ∧ k ≤ cutScore side x y p q (L++A) B := by
  induction V generalizing L with
  | nil =>
    simp [scan]
    constructor
    · exact fun h => ⟨[],[],⟨rfl,rfl⟩,by simpa using h⟩
    · rintro ⟨_,_,⟨rfl,rfl⟩,h⟩
      simpa using h
  | cons z V ih =>
    rw [scan,split_max,ih]
    constructor
    · rintro (h|⟨A,B,rfl,h⟩)
      · exact ⟨[],_,rfl,by simpa using h⟩
      · exact ⟨z::A,B,rfl,by simpa using h⟩
    · rintro ⟨A,B,hv,h⟩
      cases A with
      | nil =>
        cases hv
        exact Or.inl (by simpa using h)
      | cons t A =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj hv
        exact Or.inr ⟨A,B,rfl,by simpa using h⟩

theorem le_inside (hk : 0<k) :
    k ≤ scan side x y p q [] V ↔ Interior side x y p q V k := by
  rw [le_scan]
  constructor
  · rintro ⟨A,B,rfl,h⟩
    rw [List.nil_append,cutScore] at h
    split at h
    · omega
    · exact ⟨A,B,rfl,by omega,by omega,by omega⟩
  · rintro ⟨A,B,rfl,hA,hB,he⟩
    exact ⟨A,B,rfl,by rw [List.nil_append,cutScore,if_neg (by omega)]; omega⟩

def edgeScore (side : Bool) (y : α) (q : Nat) (V : List α) :=
  min (q+fee side-1) (other y V-fee side)

theorem le_edge (hk : 0<k) :
    k ≤ edgeScore side y q V ↔ EdgeRoom side y q V k := by
  unfold edgeScore EdgeRoom
  omega

def score (side : Bool) (x y : α) (p q : Nat) (V : List α) :=
  max 1 (max (scan side x y p q [] V)
    (max (edgeScore side y q V) (edgeScore side x p V.reverse)))

theorem le_score (hk : 2≤k) :
    k ≤ score side x y p q V ↔ Room side x y p q V k := by
  have ht : 0<k := by omega
  rw [score,split_max,split_max,split_max,le_inside ht,le_edge ht,le_edge ht]
  exact or_iff_right (by omega)

theorem envelope (hx : x≠y) (hp : 0<p) (hq : 0<q) :
    (∀ k, 0<k → k≤score side x y p q V → Degree side x y p q V k) ∧
    (∀ n, Degree side x y p q V n → n ≤ score side x y p q V + 1) := by
  constructor
  · intro k hk he
    by_cases h : k=1
    · subst k
      cases side <;> simp [Degree] <;> exact one_attained _ _
    exact attainable hx hp hq (by omega) ((le_score (by omega)).mp he)
  · intro n hn
    have hh : 1 ≤ score side x y p q V := Nat.le_max_left _ _
    by_cases he : n ≤ score side x y p q V + 1
    · exact he
    have ht := room_of_degree hn hp hq (by omega : 2≤score side x y p q V+1) (by omega)
    have := (le_score (by omega)).mpr ht
    omega

theorem highest (side : Bool) (V : List α) (hx : x≠y) (hp : 0<p) (hq : 0<q) :
    ∃ n, (n=score side x y p q V ∨ n=score side x y p q V+1) ∧
      ∀ k, Degree side x y p q V k ↔ 0<k ∧ k≤n := by
  obtain ⟨lower,upper⟩ := envelope (side:=side) (V:=V) hx hp hq
  have pos : ∀ k, Degree side x y p q V k → 0<k := by
    intro k h
    obtain ⟨W,hW⟩ := cost_of_degree h
    cases side <;> simp [Cost] at hW <;> exact hW.1
  by_cases ht : Degree side x y p q V (score side x y p q V+1)
  · refine ⟨_,Or.inr rfl,fun k => ⟨fun h => ⟨pos k h,upper k h⟩,?_⟩⟩
    rintro ⟨hk,he⟩
    by_cases hh : k=score side x y p q V+1
    · exact hh.symm ▸ ht
    exact lower k hk (by omega)
  · refine ⟨_,Or.inl rfl,fun k => ⟨?_,fun h => lower k h.1 h.2⟩⟩
    intro h
    have hg : k ≠ score side x y p q V+1 := fun he => ht (he ▸ h)
    have := upper k h
    exact ⟨pos k h,by omega⟩

end Hughes.Gap.Transition
