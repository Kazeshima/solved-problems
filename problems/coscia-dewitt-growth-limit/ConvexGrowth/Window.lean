import Mathlib.Data.Nat.Find
import ConvexGrowth.Seam

/-! States of the bounded-offset walk. The offset zero stands for
the least unused label, so both backward differences may be negative. -/
namespace ConvexGrowth.Window
open LocalConvex List

structure State where
  x : ℤ
  y : ℤ
  used : Finset ℕ
  deriving DecidableEq

def root : State := ⟨-2,-1,∅⟩

def Inside (W : ℕ) (s : State) :=
  -(2*((W:ℤ)+1)) ≤ s.x ∧ s.x ≤ W ∧
  -((W:ℤ)+1) ≤ s.y ∧ s.y ≤ W ∧
  ∀ i ∈ s.used, 1 ≤ i ∧ i ≤ W

def advance (s : State) (d r : ℕ) : State :=
  ⟨s.y-r,(d:ℤ)-r,
    ((insert d s.used).filter (fun x => r < x)).image (fun x => x-r)⟩

def Gap (s : State) (d r : ℕ) :=
  r ∉ insert d s.used ∧ ∀ x < r, x ∈ insert d s.used

def Legal (k W : ℕ) (s : State) (d r : ℕ) :=
  d ≤ W ∧ d ∉ s.used ∧ s.x+d ≤ 2*s.y+k ∧ Gap s d r

def Tracks (k W : ℕ) (p : List ℕ) (u : ℕ) (s : State) :=
  Inside W s ∧ Good k p ∧ p.Nodup ∧
  (∀ z, z ∈ p ↔ z < u ∨ (u ≤ z ∧ z-u ∈ s.used)) ∧
  ∃ (l : List ℕ) (a b : ℕ), p = l++[a,b] ∧ s.x=(a:ℤ)-u ∧ s.y=(b:ℤ)-u

variable {k W u d r r' : ℕ} {p : List ℕ} {s : State}

theorem gap_unique (h : Gap s d r) (h' : Gap s d r') : r=r' := by
  rcases lt_trichotomy r r' with h₁|h₁|h₁
  · exact False.elim (h.1 (h'.2 r h₁))
  · exact h₁
  · exact False.elim (h'.1 (h.2 r' h₁))

theorem gap_exists (hs : Inside W s) (hd : d ≤ W) : ∃ r, Gap s d r := by
  classical
  have hh : ∃ r, r ∉ insert d s.used := by
    refine ⟨W+1,?_⟩
    intro he
    rcases Finset.mem_insert.mp he with he|he
    · omega
    have := hs.2.2.2.2 _ he
    omega
  exact ⟨Nat.find hh,Nat.find_spec hh,fun _ h => not_not.mp (Nat.find_min hh h)⟩

theorem mem_advance (s : State) (d r y : ℕ) :
    y ∈ (advance s d r).used ↔ 0 < y ∧ y+r ∈ insert d s.used := by
  simp only [advance,Finset.mem_image,Finset.mem_filter]
  constructor
  · rintro ⟨x,⟨hx,h⟩,rfl⟩
    rw [Nat.sub_add_cancel h.le]
    exact ⟨by omega,hx⟩
  · rintro ⟨hy,h⟩
    exact ⟨y+r,⟨h,by omega⟩,by omega⟩

theorem bounded (hs : Inside W s) (h : Legal k W s d r) :
    Inside W (advance s d r) := by
  have hl : ∀ i ∈ insert d s.used, i ≤ W := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact h.1
    exact (hs.2.2.2.2 i hi).2
  have hr : r ≤ W+1 := by
    by_contra hn
    have := hl (W+1) (h.2.2.2.2 _ (by omega))
    omega
  have hd := h.1
  unfold Inside at hs ⊢
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp only [advance]; omega
  · simp only [advance]; omega
  · simp only [advance]; omega
  · simp only [advance]; omega
  intro i hi
  obtain ⟨hi,hj⟩ := (mem_advance _ _ _ _).mp hi
  have := hl _ hj
  omega

theorem start (k W : ℕ) : Tracks k W [0,1] 2 root := by
  refine ⟨?_,good_short (by simp),by simp,?_,[],0,1,rfl,?_,?_⟩
  · refine ⟨?_,?_,?_,?_,by simp [root]⟩ <;> simp only [root] <;> omega
  · intro z
    simp [root]
    omega
  · rfl
  · rfl

theorem marked_after (hp : Tracks k W p u s) (hg : Gap s d r) (z : ℕ) :
    z ∈ p++[u+d] ↔ z < u+r ∨ (u+r ≤ z ∧ z-(u+r) ∈ (advance s d r).used) := by
  have hh : z ∈ p++[u+d] ↔ z < u ∨ (u ≤ z ∧ z-u ∈ insert d s.used) := by
    rw [mem_append,mem_singleton,hp.2.2.2.1,Finset.mem_insert]
    constructor
    · rintro (hh|hh)
      · exact hh.imp_right (fun h => ⟨h.1,.inr h.2⟩)
      exact .inr ⟨by omega,.inl (by omega)⟩
    rintro (h|⟨h,h'|h'⟩)
    · exact .inl (.inl h)
    · exact .inr (by omega)
    exact .inl (.inr ⟨h,h'⟩)
  rw [hh,mem_advance]
  rcases lt_trichotomy z (u+r) with h|h|h
  · have := hg.2 (z-u)
    by_cases hu : z < u
    · exact iff_of_true (.inl hu) (.inl h)
    exact iff_of_true (.inr ⟨by omega,this (by omega)⟩) (.inl h)
  · subst z
    simp [hg.1]
  · rw [show z-(u+r)+r=z-u by omega]
    simp only [show ¬ z<u by omega,show u ≤ z by omega,show ¬ z<u+r by omega,
      show u+r ≤ z by omega,show 0 < z-(u+r) by omega,false_or,true_and]

theorem advance_tracks (hp : Tracks k W p u s) (h : Legal k W s d r) :
    Tracks k W (p++[u+d]) (u+r) (advance s d r) := by
  have hu : u+d ∉ p := by
    rw [hp.2.2.2.1,Nat.add_sub_cancel_left]
    exact fun h' => h'.elim (by omega) (fun he => h.2.1 he.2)
  obtain ⟨l,a,b,he,hx,hy⟩ := hp.2.2.2.2
  refine ⟨bounded hp.1 h,?_,?_,marked_after hp h.2.2.2,l++[a],b,u+d,?_,?_,?_⟩
  · have hh := hp.2.1
    have := h.2.2.1
    rw [he] at hh ⊢
    simp only [List.append_assoc,cons_append,nil_append]
    exact snoc_iff.mpr ⟨by omega,hh⟩
  · exact nodup_append.mpr ⟨hp.2.2.1,by simp,by simpa using hu⟩
  · simp [he]
  · simp only [advance]; omega
  · simp only [advance]; omega

end ConvexGrowth.Window
