import Shared.Action
import Shared.Split

/-!
Cost comparison by disjoint changes of tags. A tile is either an
excursion with complementary labels or a pair of solid blocks of
the same letter.
-/

namespace Hughes.Gap.Shared

variable {α : Type} {x y : α} {l r m n : Mask α} {u v w s : List α} {a b : Bool}

def Pair (m : Mask α) : Prop :=
  ∃ (b : Bool) (x : α) (u v : List α), u ≠ [] ∧ v ≠ [] ∧
    Pure x u ∧ Pure x v ∧ m = ink b u ++ ink (!b) v

def Tile (m : Mask α) := Pair m ∨ Twin m

def OptionalAct (m : Mask α) : Prop := m = [] ∨ ∃ n, Act m n

theorem OptionalAct.append (h : OptionalAct m) (k : Act l r) : OptionalAct (m++l) := by
  rcases h with rfl|⟨n,hs⟩
  · exact Or.inr ⟨_,k⟩
  · exact Or.inr ⟨_,hs.append k⟩

theorem OptionalAct.prepend (h : OptionalAct m) (k : Act l r) :
    ∃ n, Act (l++m) n := by
  rcases h with rfl|⟨n,hs⟩
  · exact ⟨_,by simpa using k⟩
  · exact ⟨_,k.append hs⟩

structure Headed (m n : Mask α) : Prop extends Act m n where
  tile : ∃ t r, m = t++r ∧ Tile t ∧ OptionalAct r

theorem Headed.single (h : Act m n) (ht : Tile m) : Headed m n :=
  ⟨h,m,[],by simp,ht,Or.inl rfl⟩

theorem Headed.append (h : Headed l m) (k : Headed r n) : Headed (l++r) (m++n) := by
  obtain ⟨z,s,rfl,hz,hs⟩ := h.tile
  exact ⟨h.toAct.append k.toAct,z,s++r,by simp,hz,hs.append k.toAct⟩

inductive Plan : Mask α → Mask α → Prop
  | nil : Plan [] []
  | keep (z : Bool × α) {m n} (h : Plan m n) : Plan (z::m) (z::n)
  | edit {l m r n} (k : Headed l m) (h : Plan r n) : Plan (l++r) (m++n)

theorem Plan.refl (m : Mask α) : Plan m m := by
  induction m with
  | nil => exact .nil
  | cons z m ih => exact .keep z ih

theorem Plan.append (h : Plan l m) (k : Plan r n) : Plan (l++r) (m++n) := by
  induction h with
  | nil => exact k
  | keep z _ ih => exact .keep z ih
  | edit h _ ih => simpa using edit h ih

theorem Plan.one (h : Headed m n) : Plan m n := by
  simpa using Plan.edit h .nil

theorem Plan.twin (h : Twin m) (hne : m ≠ []) : Plan m (flip m) := by
  have hs : Same m (flip m) := by obtain ⟨_,_,_,_,_,hk,_⟩ := h; exact hk
  exact .one (.single (.of_twin hne hs) (Or.inr h))

theorem Plan.pair (hu : u ≠ []) (hv : v ≠ []) (pu : Pure x u) (pv : Pure x v) (b : Bool) :
    Plan (ink b u ++ ink (!b) v) (ink (!b) v ++ ink b u) := by
  have e := (pu.append pv).eq (pv.append pu) (by simp [Nat.add_comm])
  exact .one (.single (.pair hu hv _ e) (Or.inl ⟨b,x,u,v,hu,hv,pu,pv,rfl⟩))

def Cheaper (m n : Mask α) : Prop :=
  ∀ a b, ∃ p, Plan m p ∧ walk a p b ≤ walk a n b

def Loose (m : Mask α) : Prop :=
  ∀ a b, ∃ p, Plan m p ∧ walk a p b < walk a m b

def Covers (m n : Mask α) : Prop := Cheaper m n ∨ Loose m

theorem Plan.covers (h : Plan m n) : Covers m n :=
  Or.inl fun _ _ => ⟨n,h,Nat.le_refl _⟩

theorem Covers.refl (m : Mask α) : Covers m m := (Plan.refl _).covers

theorem Covers.append (h : Covers l m) (k : Covers r n) : Covers (l++r) (m++n) := by
  rcases h with h|h
  · rcases k with k|k
    · left
      intro a b
      obtain ⟨p,hp,c⟩ := h a (hd n b)
      have ha : walk a (p++n) b ≤ walk a (m++n) b := by
        rw [walk_app',walk_app']
        omega
      obtain ⟨q,hq,d⟩ := k (tl a p) b
      refine ⟨_,hp.append hq,Nat.le_trans ?_ ha⟩
      rw [walk_app,walk_app]
      omega
    · right
      intro a b
      obtain ⟨p,hp,c⟩ := k (tl a l) b
      refine ⟨_,(Plan.refl l).append hp,?_⟩
      rw [walk_app,walk_app]
      omega
  · right
    intro a b
    obtain ⟨p,hp,c⟩ := h a (hd r b)
    refine ⟨_,hp.append (.refl r),?_⟩
    rw [walk_app',walk_app']
    omega

end Hughes.Gap.Shared
