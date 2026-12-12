import Marker.Frame
import Marker.Ends

/-!
# Charges seen from one side

The right side of the proof uses the same statement after reversal.
The quantity g records whether the final gap contributes once the
following non-x letter z is included.
-/

namespace Hughes.Gap
variable {α : Type} {x y z t : α} {a b s w l r u v : List α}
  {c i j p d f g k : Nat}

structure Side (x z : α) (a s : List α) (p d g : Nat) : Prop where
  openGap : Expansion x a s p d
  closedGap : Expansion x (a++[z]) (s++[z]) p (d+g)

variable [DecidableEq α]

theorem make_side (hz : z ≠ x) (h : d ≤ other x a) :
    ∃ s, Side x z a s d d 0 := by
  obtain ⟨s,hs⟩ := expand_any x a (Nat.le_refl d) h
  exact ⟨s,hs,hs.close rfl hz⟩

theorem make_active (hz : z ≠ x) (h : d ≤ other x a) (hp : d < p) :
    ∃ s, Side x z a s p d 1 := by
  cases p with
  | zero => omega
  | succ p =>
    obtain ⟨s,hs⟩ := expand_any x a (by omega : d ≤ p) h
    exact ⟨s++[x],hs.extra_last,by simpa using hs.grow hz⟩

theorem side_cap (hz : z ≠ x) (ht : t ≠ x) (hy : y ≠ x)
    (he : Expansion x a s p d) (hb : l++r = frame x a z c t b)
    (ho : u++y::v = patternWord x y s z i j t w)
    (hh : Expansion x l u (p+f) k) (hstop : Blocked x y c t b i j f) :
    other x u ≤ other x s + 2 ∧
    (other x u = other x s + 2 → c ≤ i ∧ y = t) := by
  let stage := flank x s z i ++ y::run x j
  have hw : stage++t::w.reverse = u++y::v := by
    simp [stage,flank,ho,pattern_unfold]
  have hs : other x stage = other x s + 2 := by
    simp [stage,flank,other,hz,hy]
  constructor
  · by_cases h : other x stage < other x u
    · obtain ⟨o,he'⟩ := beyond hw h
      have hh' : Weave (run x (p+f)) l (s++z::(run x i++y::(run x j++t::o))) := by
        simpa [he',stage,flank] using hh.weave
      exact False.elim (past_impossible hz ht hy he hb hh' hstop)
    · omega
  · intro hn
    obtain ⟨rfl,rfl,_⟩ := match_nonx hw (hs.trans hn.symm) ht hy
    have hh' : Weave (run x (p+f)) l (s++z::(run x i++t::run x j)) := by
      simpa [stage,flank] using hh.weave
    obtain ⟨_,u',m,hu',hm,_,_⟩ := anchor (x:=x) hh' hb he.other_eq hz hz
    obtain ⟨_,_,n,_,_,hle,he'⟩ :=
      anchor (x:=x) (a:=run x c) hm hu'.symm (by simp) ht ht
    rw [run_len,run_len] at he'
    exact ⟨by omega,rfl⟩

theorem Side.pay (hd : Side x z a s p d g) (hz : z ≠ x) (ht : t ≠ x) (hy : y ≠ x)
    (hb : l++r = frame x a z c t b) (ho : u++y::v = patternWord x y s z i j t w)
    (hh : Expansion x l u (p+f) k) (hstop : Blocked x y c t b i j f)
    (hgain : 0 < g ∨ i ≠ c) :
    other x u ≤ other x s + 2 ∧
    (other x s ≤ other x u → d ≤ k) ∧
    (other x s + 1 ≤ other x u → d+g ≤ k) ∧
    (other x u = other x s + 2 → d+1 ≤ k) := by
  obtain ⟨h₁,h₂⟩ := side_cap hz ht hy hd.openGap hb ho hh hstop
  have ha : other x s + 1 ≤ other x u → d+g ≤ k := by
    intro hn
    apply hd.closedGap.mono hh (u':=r) (s':=y::v)
      (v':=run x c++t::b.reverse) (w':=run x i++y::(run x j++t::w.reverse))
    · simp [hb,frame]
    · simp [ho,pattern_unfold]
    · simpa [other,hz] using hn
  refine ⟨h₁,?_,ha,?_⟩
  · intro hn
    exact hd.openGap.mono hh hb.symm (by rw [ho,pattern_unfold]) hn
  · intro hn
    obtain ⟨hc,rfl⟩ := h₂ hn
    rcases hgain with hg|hi
    · have := ha (by omega)
      omega
    obtain ⟨q,hq⟩ := hd.closedGap.charge_next (by omega : c < i) hy
    have hv : d+g+1 ≤ k := by
      apply hq.mono hh (u':=r) (s':=y::v)
        (v':=b.reverse) (w':=run x j++y::w.reverse)
      · simp [hb,frame]
      · simp [ho,pattern_unfold]
      · simp [other,hz,hy]
        omega
    omega

end Hughes.Gap
