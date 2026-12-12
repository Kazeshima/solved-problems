import Shared.Walk

/-!
Switch-preserving changes of both end tags. Such changes compose
by concatenation. When put in context they save one run precisely
when both outer cuts were switches.
-/

namespace Hughes.Gap.Shared

variable {α : Type} {l r m n : Mask α} {u v : List α} {b : Bool}

structure Act (m n : Mask α) : Prop where
  same : Same m n
  ne : m ≠ []
  heads : ∀ a, hd n a = !hd m a
  tails : ∀ a, tl a n = !tl a m
  switches : ∀ a b, walk a n b = walk (!a) m (!b)

@[simp] theorem hd_flip (a : Bool) (m : Mask α) :
    hd (flip m) a = !hd m (!a) := by
  cases m with
  | nil => simp
  | cons z r => rcases z with ⟨b,x⟩; rfl

@[simp] theorem tl_flip (a : Bool) (m : Mask α) :
    tl a (flip m) = !tl (!a) m := by
  rw [tl,flip,List.map_reverse.symm]
  exact hd_flip _ _

theorem Act.of_twin (ne : m ≠ []) (hs : Same m (flip m)) : Act m (flip m) :=
  ⟨hs,ne,fun a => by rw [hd_flip, hd_def ne (!a) a],
    fun a => by rw [tl_flip, tl_def ne (!a) a],fun _ _ => walk_flip _ _ _⟩

theorem Act.ne' (h : Act m n) : n ≠ [] := by
  intro hn
  have he := same_size h.same
  rw [hn] at he
  exact h.ne (List.length_eq_zero_iff.mp he)

theorem Act.append (h : Act l m) (k : Act r n) : Act (l++r) (m++n) := by
  refine ⟨same_app h.same k.same,by simp [h.ne],?_,?_,?_⟩
  · intro a
    rw [hd_append,hd_append,h.heads,hd_def h.ne (hd n a) (hd r a)]
  · intro a
    rw [tl_append,tl_append,k.tails,tl_def k.ne (tl a m) (tl a l)]
  · intro a b
    rw [walk_app,walk_app,h.switches,k.switches,h.tails,Bool.not_not,tl_def h.ne (!a) a]

theorem Act.saving (h : Act m n) (a b : Bool) :
    walk a n b < walk a m b ↔ hd m a ≠ a ∧ tl b m ≠ b := by
  rw [h.switches]
  have hw (c d : Bool) :
      walk c m d = ch c (hd m a) + walk (hd m a) m (tl b m) + ch (tl b m) d := by
    have hl : walk c m d = ch c (hd m a) + walk (hd m a) m d := by
      cases m with
      | nil => exact (h.ne rfl).elim
      | cons z r =>
        rcases z with ⟨f,x⟩
        simp
    rw [hl]
    have hr (m : Mask α) (hm : m ≠ []) (e : Bool) :
        walk e m d = walk e m (tl b m) + ch (tl b m) d := by
      obtain ⟨t,z,rfl⟩ := last_split m (List.length_pos_iff.mpr hm)
      rcases z with ⟨f,x⟩
      simp [walk_snoc]
    rw [hr m h.ne, Nat.add_assoc]
  rw [hw (!a) (!b),hw a b]
  generalize hd m a = x
  generalize tl b m = y
  cases a <;> cases b <;> cases x <;> cases y <;> simp [ch] <;> omega

theorem walk_two (hu : u ≠ []) (hv : v ≠ []) (a b c : Bool) :
    walk a (ink b u ++ ink (!b) v) c = ch a b + 1 + ch (!b) c := by
  rw [walk_prefix hu,walk_ink hv,ch_not,Nat.add_assoc]

theorem Act.pair (hu : u ≠ []) (hv : v ≠ []) (b : Bool) (h : u++v = v++u) :
    Act (ink b u ++ ink (!b) v) (ink (!b) v ++ ink b u) := by
  refine ⟨⟨by simpa using h,?_,?_⟩,?_,?_,?_,?_⟩
  · cases b <;> simp [ins]
  · cases b <;> simp [base]
  · intro hn
    have := congrArg List.length hn
    simp [hu,hv] at this
  · intro c
    rw [hd_append,hd_append,hd_ink hv,hd_ink hu]
  · intro c
    simp [tl_ink hv,tl_ink hu]
  · intro c d
    rw [walk_two hu hv,walk_prefix hv,walk_ink hu]
    cases c <;> cases d <;> cases b <;> simp [ch] <;> omega

end Hughes.Gap.Shared
