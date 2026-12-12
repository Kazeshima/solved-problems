import ConvexGrowth.Window
import ConvexGrowth.Frame

/-! Legal walks and their unique translation back to lists. -/
namespace ConvexGrowth.Window
open LocalConvex List

abbrev Commands := List (ℕ × ℕ)

def Allowed (k W : ℕ) : State → Commands → Prop
  | _, [] => True
  | s, (d,r)::p => Legal k W s d r ∧ Allowed k W (advance s d r) p

def lastState : State → Commands → State
  | s, [] => s
  | s, (d,r)::p => lastState (advance s d r) p

def write : ℕ → Commands → List ℕ
  | _, [] => []
  | u, (d,r)::p => (u+d) :: write (u+r) p

def closed (k W : ℕ) (c : Commands) :=
  Allowed k W root c ∧ lastState root c = root

variable {k W u : ℕ} {p q : List ℕ} {s : State} {c c' : Commands}

theorem write_length (u : ℕ) (c : Commands) : (write u c).length = c.length := by
  induction c generalizing u with
  | nil => rfl
  | cons a c ih => rcases a with ⟨d,r⟩; rw [write,length_cons,ih,length_cons]

theorem write_inj (h : Allowed k W s c) (h' : Allowed k W s c')
    (he : write u c = write u c') : c=c' := by
  induction c generalizing s u c' with
  | nil =>
    cases c' with
    | nil => rfl
    | cons a _ => rcases a with ⟨d,r⟩; simp [write] at he
  | cons a c ih =>
    rcases a with ⟨d,r⟩
    cases c' with
    | nil => simp [write] at he
    | cons b c' =>
      rcases b with ⟨e,t⟩
      rw [write,write] at he
      rw [Allowed] at h h'
      have h₀ := Nat.add_left_cancel (cons.inj he).1
      subst e
      have h₁ := gap_unique h.1.2.2.2 h'.1.2.2.2
      subst t
      rw [ih h.2 h'.2 (cons.inj he).2]

theorem track_write (hp : Tracks k W p u s) (h : Allowed k W s c) :
    ∃ v, Tracks k W (p++write u c) v (lastState s c) := by
  induction c generalizing p u s with
  | nil => exact ⟨u,by simpa [write,lastState] using hp⟩
  | cons a c ih =>
    rcases a with ⟨d,r⟩
    rw [Allowed] at h
    simpa only [write,lastState,List.append_assoc,singleton_append] using
      ih (advance_tracks hp h.1) h.2

theorem recover_walk (hp : Tracks k W p u s)
    (hg : Good k (p++q)) (hu : (p++q).Nodup) (hw : ∀ z ∈ q, z ≤ W) :
    ∃ c, Allowed k W s c ∧ write u c = q := by
  induction q generalizing p u s with
  | nil => exact ⟨[],trivial,rfl⟩
  | cons z q ih =>
    have hz : z ∉ p := fun h => (nodup_append.mp hu).2.2 h (by simp)
    rw [hp.2.2.2.1] at hz
    let d := z-u
    have he : u+d = z := by unfold d; omega
    have hd : d ≤ W := by have := hw z (by simp); unfold d; omega
    obtain ⟨r,hr⟩ := gap_exists hp.1 hd
    have h : Legal k W s d r := by
      obtain ⟨l,a,b,hl,hx,hy⟩ := hp.2.2.2.2
      have hh := hg l a b z q (by simp [hl])
      exact ⟨hd,fun h => hz (.inr ⟨by omega,h⟩),by omega,hr⟩
    obtain ⟨c,hc,hw'⟩ := ih (advance_tracks hp h)
      (by simpa only [he,List.append_assoc,singleton_append] using hg)
      (by simpa only [he,List.append_assoc,singleton_append] using hu)
      (fun x hx => hw x (by simp [hx]))
    exact ⟨(d,r)::c,⟨h,hc⟩,by rw [write,he,hw']⟩

end ConvexGrowth.Window

/-! Every walk returning to the initial state writes a framed
permutation. Conversely a wide enough window sees every such permutation. -/
namespace ConvexGrowth.Window
open LocalConvex List

variable {k W u n : ℕ} {p : List ℕ} {s : State} {c : Commands}

theorem root_perm (h : Tracks k W p u root) : IsPerm k u p := by
  refine ⟨?_,h.2.1⟩
  apply (perm_ext_iff_of_nodup h.2.2.1 nodup_range).mpr
  intro x
  simp [h.2.2.2.1 x,root]

theorem closed_perm (h : closed k W c) : 0::1::write 2 c ∈ framed k (c.length+2) := by
  obtain ⟨u,hu⟩ := track_write (start k W) h.1
  rw [h.2] at hu
  have hp := root_perm hu
  have hh : c.length+2 = u := by simpa [write_length] using hp.length
  rw [hh]
  obtain ⟨l,a,b,hl,hx,hy⟩ := hu.2.2.2.2
  simp only [root] at hx hy
  exact mem_framed.mpr ⟨hp,by omega,⟨_,rfl⟩,l,by
    rw [show u-2=a by omega,show u-1=b by omega]; exact hl⟩

theorem final_root (h : Tracks k W p u s) (hp : p ∈ framed k n) : s=root := by
  obtain ⟨hh,hn,_,l,he⟩ := mem_framed.mp hp
  have hm (x : ℕ) : x < n ↔ x < u ∨ (u ≤ x ∧ x-u ∈ s.used) := by
    rw [← h.2.2.2.1,hh.1.mem_iff,mem_range]
  have hz : (0:ℕ) ∉ s.used := fun h₀ => by have := h.1.2.2.2.2 _ h₀; omega
  have hu : u=n := by
    apply Nat.le_antisymm
    · by_contra ht
      exact Nat.lt_irrefl n ((hm n).mpr (.inl (by omega)))
    · by_contra ht
      have hh := (hm u).mp (by omega)
      exact hz (by simpa using hh)
  have hs : s.used=∅ := by
    ext d
    have hh := hm (u+d)
    rw [Nat.add_sub_cancel_left] at hh
    simp
    intro hd
    have := hh.mpr (.inr ⟨by omega,hd⟩)
    omega
  obtain ⟨t,a,b,hl,hx,hy⟩ := h.2.2.2.2
  have ht : t.length = l.length := by
    have := congrArg List.length (hl.symm.trans he)
    simpa using this
  have := append_inj_right (hl.symm.trans he) ht
  simp only [cons.injEq] at this
  have hx' : s.x = -2 := by omega
  have hy' : s.y = -1 := by omega
  cases s
  simp only at hx' hy' hs
  simp [root,hx',hy',hs]

theorem framed_walk (hp : p ∈ framed k n) (hw : n ≤ W+1) :
    ∃ c, closed k W c ∧ c.length+2=n ∧ 0::1::write 2 c=p := by
  obtain ⟨hh,_,⟨q,rfl⟩,_⟩ := mem_framed.mp hp
  have hu := hh.1.nodup_iff.mpr nodup_range
  have hl : ∀ z ∈ q, z ≤ W := by
    intro z hz
    have : z < n := mem_range.mp (hh.1.mem_iff.mp (by simp [hz]))
    omega
  obtain ⟨c,hc,he⟩ := recover_walk (start k W) (q:=q) hh.2 hu hl
  obtain ⟨u,hu⟩ := track_write (start k W) hc
  rw [he] at hu
  have hd : c.length = q.length := by rw [← write_length 2 c,he]
  refine ⟨c,⟨hc,final_root hu hp⟩,?_,by rw [he]⟩
  simpa [hd] using hh.length

end ConvexGrowth.Window
