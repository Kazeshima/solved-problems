import ConvexGrowth.Bars
import Mathlib.Data.Fintype.Prod

/-! A code for the coarse words. The first two entries and the
nonnegative second-difference deficits determine the whole word.
Prepending two zero deficits makes the code length exactly n. -/
namespace ConvexLarge
open List LocalConvex ConvexGrowth

abbrev Cuts (J n : ℕ) :=
  ↥(((range ((J+3)*n)).sublistsLen n).toFinset)

def Encodes (J n : ℕ) (w : List ℕ) (d : Fin n × Fin n × Cuts J n) :=
  ∃ p : List ℕ, w=d.1.val::d.2.1.val::p ∧
    d.2.2.val=bars 0 (0::0::deficits J d.1.val d.2.1.val p)

variable {J n : ℕ} {u w : List ℕ} {d : Fin n × Fin n × Cuts J n}

theorem cuts_card (J n : ℕ) : Fintype.card (Cuts J n) ≤ ((J+3)*n).choose n := by
  unfold Cuts
  rw [Fintype.card_coe]
  simpa only [length_sublistsLen,length_range] using
    toFinset_card_le ((range ((J+3)*n)).sublistsLen n)

theorem Encodes.exists (hn : 2 ≤ n) (hl : w.length=n)
    (hg : Good J w) (hb : ∀ x ∈ w, x < n) :
    ∃ d, Encodes J n w d := by
  obtain ⟨a,b,p,rfl⟩ : ∃ a b p, w=a::b::p := by
    match w with
    | [] => simp at hl; omega
    | [_] => simp at hl; omega
    | a::b::p => exact ⟨a,b,p,rfl⟩
  let z := 0::0::deficits J a b p
  have hz : z.length=n := by simpa [z,deficits_length] using hl
  have hs : z.sum + z.length ≤ (J+3)*n := by
    rw [hz,Nat.add_mul]
    have he := path_sum (n:=n) hg (fun x hx => (hb x hx).le)
    have := Nat.mul_le_mul_left J (show p.length ≤ n by simp at hl; omega)
    simp only [z,sum_cons,zero_add]
    omega
  have hc : bars 0 z ∈ ((range ((J+3)*n)).sublistsLen n).toFinset := by
    rw [mem_toFinset,mem_sublistsLen,range_eq_range']
    exact ⟨bars_sub _ hs,(bars_length _ _).trans hz⟩
  exact ⟨(⟨a,hb _ (by simp)⟩,⟨b,hb _ (by simp)⟩,⟨_,hc⟩),p,rfl,rfl⟩

theorem Encodes.unique (hw : Encodes J n w d) (hu : Encodes J n u d)
    (gw : Good J w) (gu : Good J u) : w=u := by
  obtain ⟨p,rfl,hp⟩ := hw
  obtain ⟨q,rfl,hq⟩ := hu
  have hh := (cons.inj (cons.inj (bars_inj (hp.symm.trans hq))).2).2
  rw [← restore_deficits gw,hh,restore_deficits gu]

end ConvexLarge
