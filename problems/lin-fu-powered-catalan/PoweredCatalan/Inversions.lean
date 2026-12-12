import PoweredCatalan.ActiveFlags
import PoweredCatalan.Distribution

/-! The two distributions on permutations and inversion sequences. -/

noncomputable section
namespace PoweredCatalan
open Finset
open scoped Classical

def box (k : ℕ) : ℕ → Finset Word
  | 0 => {[]}
  | n+1 => (range (k+1)).biUnion fun x => (box (k+1) n).image (x :: ·)

def inversions (n : ℕ) := (box 0 n).filter No110

def perms (n : ℕ) := avoiders (List.range' 1 n)

def invView (w : Word) : View :=
  ⟨w.count 0,maxCount 0 w,rmin w,rep w,maxEnd 1 0 w,mex w + 1,early w⟩

variable {x n k : ℕ} {s : Trace} {w : Word} {a : Word}

theorem mem_box : w ∈ box k n ↔ w.length = n ∧ Bound k w := by
  induction n generalizing k w with
  | zero =>
    cases w <;> simp [box,Bound]
  | succ n ih =>
    cases w with
    | nil => simp [box]
    | cons x w =>
      simp only [box,mem_biUnion,mem_range,mem_image,ih,List.cons.injEq,List.length_cons,
        Nat.succ.injEq,Bound,Nat.lt_succ_iff]
      constructor
      · rintro ⟨_,hx,_,⟨hl,hw⟩,rfl,rfl⟩
        exact ⟨hl,hx,hw⟩
      · rintro ⟨hl,hx,hw⟩
        exact ⟨_,hx,_,⟨hl,hw⟩,rfl,rfl⟩

theorem mem_inversions : w ∈ inversions n ↔ w.length = n ∧ Inv w := by
  simp only [inversions,mem_filter,mem_box,Inv,and_assoc]

theorem mem_perms : w ∈ perms n ↔ w.Perm (List.range' 1 n) ∧ Avoid w := mem_avoiders

theorem unroll_image (a : Word) :
    (paths 1 a).image unroll = inversions (a.length + 1) := by
  ext w
  rw [mem_image,mem_inversions]
  constructor
  · rintro ⟨s,h,rfl⟩
    obtain ⟨rfl,hv⟩ := mem_paths.mp h
    obtain ⟨h1,h2⟩ := unroll_valid hv
    exact ⟨by rw [length_labels,h2],h1⟩
  · exact fun g => unroll_surj a g.2 g.1

theorem unroll_view (hs : Walk 1 s) (ha : labels s = List.range' 2 n) :
    hist (2+n) (close 1 s) = invView (unroll s) := by
  obtain ⟨hl,hp⟩ := unroll_maxima hs ha
  have he : stop (2+n) s = mex (unroll s)+1 := by
    have hh := unroll_mex hs ha
    omega
  have hh : hits (close 1 s) = 1 + hits s := rfl
  have hf : lastHit (close 1 s) = max 1 (lastHit s) := rfl
  simp only [hist,invView,unroll_zero hs,hl,hp,unroll_rmin hs,unroll_rep hs,hh,hf,
    close_adds,close_ticks,close_stop,he,unroll_flags hs ha]
  rfl

theorem hist_inversions (n : ℕ) (f : View → ℤ) :
    ∑ s ∈ closed (List.range' 1 n), f (hist (n+1) s) =
      ∑ e ∈ inversions n, f (invView e) := by
  cases n with
  | zero =>
    have he : inversions 0 = {[]} := by
      ext w
      rw [mem_inversions,mem_singleton]
      constructor
      · intro h; exact List.length_eq_zero_iff.mp h.1
      · rintro rfl
        simp [Inv,Bound,No110]
    have hc : closed [] = {[]} := by simp [closed,paths,width,filter_singleton]
    have hm : mex [] = 0 := mex_exact (by simp) (by simp)
    rw [List.range'_zero,hc,he,sum_singleton,sum_singleton]
    simp [hist,invView,fan,adds,hits,ticks,total,stop,lastHit,flags,
      maxCount,maxEnd,rmin,rep,early,hm]
  | succ n =>
    have he := unroll_image (List.range' 2 n)
    rw [List.length_range'] at he
    rw [List.range'_succ,closed_cons,sum_image (fun _ _ _ _ h => close_injective 1 h),
      ← he,sum_image (unroll_inj _)]
    apply sum_congr rfl
    intro w hw
    obtain ⟨ha,hv⟩ := mem_paths.mp hw
    rw [show n+1+1 = 2+n by omega]
    exact congrArg f (unroll_view hv ha)

/-- For m = false retain all six numerical statistics. For m = true
discard the zero/minimum count and keep the early record value set. -/
theorem simultaneous (n : ℕ) (m : Bool) (f : View → ℤ) :
    ∑ w ∈ perms n, f (observe m (permView (n+1) w)) =
      ∑ e ∈ inversions n, f (observe m (invView e)) := by
  have ha : Alphabet (n+1) (List.range' 1 n) := range_alphabet (by decide) (by omega)
  exact (match_all ha m f).trans (hist_inversions n (fun v => f (observe m v)))

end PoweredCatalan
