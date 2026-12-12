import StateMaximum.RankBox
import StateMaximum.RankProcess

/-!
A public cursor for the adaptive run. It stores only the posted
offers, their ranks and the current proposer. The next proposer can
therefore be chosen without seeing any unqueried list entries.
-/

open Finset StableMatching StableMatching.Market
open scoped Classical
noncomputable section

namespace StateMaximum.RandomBlock

structure Cursor (n : ℕ) where
  log : History n
  stamp : Event n → ℕ
  row : Agent n

namespace Cursor
variable {n b : ℕ} (C : Cursor n) (H W : Finset (Agent n)) (I : Market n)

/-- Compute holders without access to the preferences. -/
def public : Finset (Agent n) :=
  (C.log.filter fun f => ¬ ∃ e ∈ C.log, e.2 = f.2 ∧
    C.stamp f * n + f.1.val < C.stamp e * n + e.1.val).image Prod.fst

def contender (q : Agent n) :=
  q ∈ H ∧ q ∉ C.public ∧ C.log.image Prod.fst ⊆ insert q C.public

def choose : Agent n :=
  if has : ∃ q, C.contender H q then has.choose else C.row

def write (r : Agent n) : Cursor n where
  log := insert (C.row,r) C.log
  stamp := Function.update C.stamp (C.row,r) (pointers C.log C.row + 1)
  row := C.row

def advance (r : Agent n) : Cursor n :=
  { C.write r with row := (C.write r).choose H }

def correct (b : ℕ) : Prop := ∀ f ∈ C.log, C.stamp f = I.grade b f

def valid (b : ℕ) : Prop :=
  C.correct I b ∧ (I.Running b H W C.log C.row ∨ I.Filled b H W C.log)

def initial (p : Agent n) : Cursor n := ⟨∅,fun _ => 0,p⟩

variable {C H W I}

theorem start {p : Agent n} (hp : p ∈ H) : (initial p).valid H W I b :=
  ⟨by simp [initial,correct],.inl (I.running_start _ _ hp)⟩

theorem public_eq (hc : C.correct I b) : C.public = (I.race b).holders C.log := by
  unfold public holders held
  congr 1
  apply filter_congr
  intro f hf
  unfold Rejected Beats
  constructor
  · intro hn
    rintro ⟨e,he,hfe,hle⟩
    refine hn ⟨e,he,hfe,?_⟩
    rw [hc _ hf,hc _ he]
    exact hle
  · intro hn
    rintro ⟨e,he,hfe,hle⟩
    rw [hc _ hf,hc _ he] at hle
    exact hn ⟨e,he,hfe,hle⟩

theorem choose_correct (hc : C.correct I b) {q : Agent n} (hq : I.Running b H W C.log q) :
    I.Running b H W C.log (C.choose H) ∧
      pointers C.log (C.choose H) = pointers C.log q := by
  have he : ∃ p, C.contender H p := by
    refine ⟨q,?_⟩
    rw [contender,public_eq hc]
    exact ⟨hq.current,hq.free,hq.single⟩
  have hu : C.contender H (C.choose H) := by
    rw [choose,dif_pos he]
    exact he.choose_spec
  rw [contender,public_eq hc] at hu
  obtain ⟨h1,h2,h3⟩ := hu
  refine ⟨⟨hq.reach,hq.rows,hq.touched,hq.designated,h1,h2,h3⟩,?_⟩
  by_cases hp : C.choose H = q
  · rw [hp]
  have ha : pointers C.log (C.choose H) = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro ht
    exact h2 ((mem_insert.mp (hq.single (pointers_pos.mp ht))).resolve_left hp)
  have hb : pointers C.log q = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro ht
    exact hq.free ((mem_insert.mp (h3 (pointers_pos.mp ht))).resolve_left (Ne.symm hp))
  exact ha.trans hb.symm

theorem progress (hc : C.correct I b) (hx : I.Running b H W C.log C.row)
    (hw : I.Initial W) (hs : H.card = W.card)
    (hb : b + pointers C.log C.row < W.card) :
    let r := I.target (b + pointers C.log C.row) C.row
    let A := C.advance H r
    A.correct I b ∧
      (I.Filled b H W A.log ∨ (I.Running b H W A.log A.row ∧
        pointers A.log A.row = min (pointers C.log C.row+1) (I.load b C.log r))) := by
  let r := I.target (b + pointers C.log C.row) C.row
  let Y := C.write r
  obtain ⟨hy,hr,_,hd,hg,step⟩ := hx.next hw hs hb
  have he : Y.correct I b := by
    intro f hf
    rcases mem_insert.mp hf with h | h
    · subst f
      unfold Y write
      simp only [Function.update_self]
      exact hg.symm
    · change Function.update C.stamp (C.row,r) (pointers C.log C.row + 1) f = _
      by_cases he : f = (C.row,r)
      · rw [he,Function.update_self]
        exact hg.symm
      · rw [Function.update_of_ne he]
        exact hc f h
  refine ⟨he,?_⟩
  rcases step with hit | ⟨q,hq,hu⟩
  · exact .inl ⟨hy,hr,hit,hd,hs⟩
  · obtain ⟨h1,h2⟩ := choose_correct he hq
    rw [hg] at hu
    exact .inr ⟨h1,h2.trans hu⟩

end Cursor
end StateMaximum.RandomBlock
