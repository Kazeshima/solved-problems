import ConvexPatterns.Domino

/-! A family of single-peaked tails of unbounded even core length. -/
namespace ConvexPatterns
open LocalConvex List

variable {a b c d k n : ℕ} {p q : List ℕ}

theorem up_good (a n k : ℕ) : Good k (range' a n 2) := by
  induction n generalizing a with
  | zero => exact good_short (by simp)
  | succ n ih =>
    match n with
    | 0 | 1 => exact good_short (by simp)
    | n+2 =>
      rw [range'_succ,range'_succ,range'_succ]
      apply good_cons.mpr
      refine ⟨by omega,?_⟩
      have hh := ih (a+2)
      rw [range'_succ,range'_succ] at hh
      exact hh

theorem up_shape (a n k : ℕ) :
    Segment k (range' a (n+2) 2) a (a+2) (a+2*n) (a+2*(n+1)) := by
  refine ⟨up_good _ _ _,?_,?_⟩
  · rw [range'_succ,range'_succ]; exact ⟨_,rfl⟩
  · rw [range'_concat,range'_concat,List.append_assoc]; exact ⟨_,rfl⟩

theorem up_perm (a n : ℕ) :
    range' a n 2 ++ range' (a+1) n 2 ~ range' a (2*n) := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)=2*n+2 by omega,range'_succ,range'_succ (s:=a+1),
        range'_succ (step:=1),range'_succ (step:=1),cons_append]
    exact .cons a (perm_middle.trans ((ih (a+2)).cons (a+1)))

def peak (a m : ℕ) :=
  range' a (m+2) 2 ++ (range' (a+1) (m+2) 2).reverse

theorem peak_shape (a m k : ℕ) :
    Segment k (peak a m) a (a+2) (a+3) (a+1) :=
  (up_shape a m k).join (up_shape (a+1) m k).rev (by omega) (by omega)

theorem peak_perm (a m : ℕ) : peak a m ~ range' a (2*(m+2)) :=
  ((Perm.refl _).append (reverse_perm _)).trans (up_perm _ _)

def trail (c d m : ℕ) := peak (c+d) m ++ (range' c d).reverse

theorem trail_perm (c d m : ℕ) : trail c d m ~ range' c (d+2*(m+2)) := by
  rw [trail,← range'_append_1]
  exact perm_append_comm.trans ((reverse_perm _).append (peak_perm _ _))

theorem trail_shift (c d m : ℕ) : (trail c d m).map Nat.succ = trail (c+1) d m := by
  unfold trail peak
  rw [show c+1+d=c+d+1 by omega]
  simp only [map_append,map_reverse]
  simp only [range'_succ_left]

theorem trail_last (c d m : ℕ) : trail c (d+1) m = trail (c+1) d m ++ [c] := by
  simp only [trail,range'_succ,reverse_cons,List.append_assoc]
  rw [show c+1+d=c+(d+1) by omega]

theorem good_snoc (hp : Good k (p++[b,c])) (h : b+d ≤ 2*c+k) :
    Good k (p++[b,c]++[d]) := by
  rw [← good_reverse,reverse_append,reverse_append,reverse_cons,reverse_cons]
  simp only [reverse_nil,nil_append,singleton_append,cons_append]
  apply good_cons.mpr
  have hh := hp.rev
  simp only [reverse_append,reverse_cons,reverse_nil,nil_append,singleton_append,cons_append] at hh
  exact ⟨by omega,hh⟩

theorem Segment.snoc (hp : Segment k p a b c d) {x : ℕ} (h : c+x ≤ 2*d+k) :
    Segment k (p++[x]) a b d x := by
  refine ⟨?_,?_,?_⟩
  · obtain ⟨s,rfl⟩ := hp.right
    exact good_snoc hp.good h
  · obtain ⟨s,rfl⟩ := hp.left
    exact ⟨s++[x],rfl⟩
  · obtain ⟨s,rfl⟩ := hp.right
    exact ⟨s++[c],by simp⟩

theorem trail_shape (c d m k : ℕ) (hk : k ≥ 1) :
    ∃ x y, Segment k (trail c d m) (c+d) (c+d+2) x y ∧
        c ≤ y ∧ y ≤ c+1 ∧ x ≤ y+2 ∧ (0<d → y=c) := by
  induction d generalizing c with
  | zero =>
    simp only [trail,range'_zero,reverse_nil,append_nil]
    exact ⟨_,_,peak_shape _ _ _,by omega⟩
  | succ d ih =>
    obtain ⟨x,y,h,h₁,h₂,h₃,_⟩ := ih (c+1)
    rw [trail_last,show c+(d+1)=c+1+d by omega]
    exact ⟨_,_,h.snoc (by omega),by omega⟩

theorem trail_snoc (c d m k : ℕ) (hk : k ≥ 1) {a : ℕ} (ha : a < c) :
    ∃ x, Segment k (trail c d m++[a]) (c+d) (c+d+2) x a := by
  obtain ⟨x,y,h,h₁,h₂,h₃,_⟩ := trail_shape c d m k hk
  exact ⟨_,h.snoc (by omega)⟩

theorem Segment.prepend (hp : Segment k p a b c d) {x : ℕ} (h : x+b ≤ 2*a+k) :
    Good k (x::p) := by
  obtain ⟨s,rfl⟩ := hp.left
  exact good_cons.mpr ⟨h,hp.good⟩

theorem Segment.prepend_two (hp : Segment k p a b c d) {x y : ℕ}
    (h₁ : x+a ≤ 2*y+k) (h₂ : y+b ≤ 2*a+k) : Good k (x::y::p) := by
  obtain ⟨s,rfl⟩ := hp.left
  exact good_cons.mpr ⟨h₁,hp.prepend h₂⟩

end ConvexPatterns
