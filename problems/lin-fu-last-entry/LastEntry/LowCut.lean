import LastEntry.Drops

/-! Unique factorization at the last entry at most x. The initial x+1
places of every inversion sequence are at most x. -/

noncomputable section
namespace LastEntry
open PoweredCatalan Finset
open scoped Classical

def vinc (n : ℕ) := (box 0 n).filter No120

def endsAt (x n : ℕ) := (vinc n).filter fun w => w.getLastD 0 = x

def ledge (x i : ℕ) :=
  (vinc (x+1+i)).filter fun w => w.getLastD 0 ≤ x

def upperPart (x i n : ℕ) :=
  (box (x+1+i) n).filter fun s => Above x s ∧ No120 s

variable {x i n : ℕ} {w p u v s : Word}

theorem mem_vinc : w ∈ vinc n ↔ w.length = n ∧ Bound 0 w ∧ No120 w := by
  simp only [vinc,mem_filter,mem_box,and_assoc]

theorem mem_ends : w ∈ endsAt x n ↔ w ∈ vinc n ∧ w.getLastD 0 = x :=
  mem_filter

theorem mem_ledge : w ∈ ledge x i ↔ w.length = x+1+i ∧
    Bound 0 w ∧ No120 w ∧ w.getLastD 0 ≤ x := by
  simp only [ledge,mem_filter,mem_vinc,and_assoc]

theorem mem_upper : w ∈ upperPart x i n ↔ w.length = n ∧
    Bound (x+1+i) w ∧ Above x w ∧ No120 w := by
  simp only [upperPart,mem_filter,mem_box,and_assoc]

theorem low_exists (hw : w.length = x+1+n) (hb : Bound 0 w) :
    ∃ i ≤ n, ∃ p s : Word, p.length = x+1+i ∧ p.getLastD 0 ≤ x ∧ Above x s ∧
      w = p ++ s := by
  induction w using List.reverseRecOn generalizing n with
  | nil => simp at hw; omega
  | append_singleton w a ih =>
    rw [List.length_append,List.length_singleton] at hw
    rw [bound_append,Nat.zero_add,Bound,Bound] at hb
    by_cases h : a ≤ x
    · exact ⟨n,le_rfl,w++[a],[],by simpa only [List.length_append,List.length_singleton],
        by simpa only [List.getLastD_concat],by simp [Above],by simp⟩
    · cases n with
      | zero => omega
      | succ n =>
        obtain ⟨i,hi,p,s,hl,hp,hs,rfl⟩ := ih (n:=n) (by omega) hb.1
        refine ⟨i,by omega,p,s++[a],hl,hp,?_,List.append_assoc _ _ _⟩
        intro j hj
        rcases List.mem_append.mp hj with hi|he
        · exact hs j hi
        · rw [List.mem_singleton.mp he]; omega

theorem low_unique (hp : p.getLastD 0 ≤ x) (hs : Above x s)
    (hu : u.getLastD 0 ≤ x) (hv : Above x v) (he : p ++ s = u ++ v) :
    p = u ∧ s = v := by
  have hn : ∀ a b t : Word, Above x (t ++ b) → (a ++ t).getLastD 0 ≤ x → t = [] := by
    intro a b t h g
    by_contra ht
    have hh := h _ (List.mem_append_left b (last_mem ht))
    cases t with
    | nil => contradiction
    | cons j t => rw [final_cons] at g; omega
  have hpu : p = u := by
    rcases List.append_eq_append_iff.mp he with ⟨t,rfl,rfl⟩ | ⟨t,rfl,rfl⟩
    · rw [hn p _ _ hs hu,List.append_nil]
    · rw [hn u _ _ hv hp,List.append_nil]
  subst u
  exact ⟨rfl,List.append_cancel_left he⟩

theorem low_join (hp : p ∈ ledge x i) (hs : s ∈ upperPart x i (n-i))
    (hi : i ≤ n) : p++s ∈ vinc (x+1+n) := by
  obtain ⟨hl,hb,hp,he⟩ := mem_ledge.mp hp
  obtain ⟨ht,hg,hs,hq⟩ := mem_upper.mp hs
  rw [mem_vinc,List.length_append,bound_append,Nat.zero_add,hl,ht,
    cut_end (by intro h; simp [h] at hl; omega) (fun j hj => he.trans (hs j hj).le)]
  exact ⟨by omega,⟨hb,hg⟩,hp,hq⟩

theorem low_split (hw : w ∈ vinc (x+1+n)) :
    ∃ i ≤ n, ∃ p ∈ ledge x i, ∃ s ∈ upperPart x i (n-i), p++s = w := by
  obtain ⟨hl,hb,hv⟩ := mem_vinc.mp hw
  obtain ⟨i,hi,p,s,hp,he,hs,rfl⟩ := low_exists hl hb
  rw [List.length_append] at hl
  rw [bound_append,Nat.zero_add,hp] at hb
  rw [cut_end (by intro h; simp [h] at hp; omega) (fun j hj => he.trans (hs j hj).le)] at hv
  exact ⟨i,hi,p,mem_ledge.mpr ⟨hp,hb.1,hv.1,he⟩,s,
    mem_upper.mpr ⟨by omega,hb.2,hs,hv.2⟩,rfl⟩

end LastEntry
