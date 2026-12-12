import ConvexGrowth.FrameLimit
import ConvexGrowth.Maps
import ConvexGrowth.Wires

/-! Appending two guard labels to a complete stack. The first is accepted
at the old end, the second is one above the first. -/
namespace ConvexGrowth
open LocalConvex ConvexPatterns List Filter Topology

def ReadyEnd (k n : ℕ) (p : List ℕ) :=
  IsPerm k n p ∧ (∃ t, p = 0::1::t) ∧
  ∃ x y q, p = q++[x,y] ∧ x+n ≤ 2*y+k

def ReadyStacks (A : Block → Prop) (k : ℕ) :=
  ∀ a, A a → 0 < a.period ∧ ∃ P : ℕ,
    ∀ b : ℕ, 0 < b → ∀ n : ℕ, P + a.period*(2*b) ≤ n →
      ∃ make : (Fin (2*b) → Fin a.choices) → List ℕ,
      (∀ p, ReadyEnd k n (make p)) ∧ Function.Injective make

variable {A : Block → Prop} {p : List ℕ} {k n x y d : ℕ}

theorem wire_accepts_top (hy : x+d ≤ y) (hz : n ≤ y+d) : x+n ≤ 2*y+k := by omega

theorem cycle_accepts_top (hk : k ≥ 3) (hy : n ≤ y+3) (hx : x < y) : x+n ≤ 2*y+k := by omega

theorem finish_stack (hr : ReadyEnd k n p) : p++[n,n+1] ∈ framed k (n+2) := by
  obtain ⟨hp,⟨t,ht⟩,x,y,q,he,hx⟩ := hr
  apply mem_framed.mpr
  refine ⟨⟨?_,?_⟩,by omega,⟨t++[n,n+1],by rw [ht]; rfl⟩,⟨p,by simp⟩⟩
  · rw [range_succ,range_succ,List.append_assoc]
    exact hp.1.append (Perm.refl _)
  · have hy : y < n := mem_range.mp (hp.1.mem_iff.mp (by rw [he]; simp))
    have hg := hp.2
    rw [he] at hg ⊢
    simp only [List.append_assoc,cons_append,nil_append]
    exact seam.mpr ⟨hg,good_cons.mpr ⟨hx,good_cons.mpr ⟨by omega,good_short (by simp)⟩⟩⟩

theorem ready_framed (hs : ReadyStacks A k) : FramedStacks A k := by
  intro a ha
  obtain ⟨hm,P,hp⟩ := hs a ha
  refine ⟨hm,P+2,?_⟩
  intro b hb n hn
  obtain ⟨l,rfl⟩ : ∃ l, n=l+2 := ⟨n-2,by omega⟩
  obtain ⟨make,hr,hi⟩ := hp b hb l (by omega)
  let f : (Fin (2*b) → Fin a.choices) → ↥(framed k (l+2)) :=
    fun p => ⟨_,finish_stack (hr p)⟩
  have hh : Function.Injective f := by
    intro p q he
    have := congrArg Subtype.val he
    exact hi (List.append_cancel_right this)
  simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,frameCount] using
    Fintype.card_le_of_injective f hh

theorem joint_growth (hk : k ≥ 3) (hs : ReadyStacks A k) (hm : SparseMaps A k) :
    Tendsto (rootCount k) atTop (𝓝 (rate k)) ∧
    Tendsto (frameRoot k) atTop (𝓝 (rate k)) ∧
    IsLUB (familyRoot '' {a | A a}) (rate k) ∧
    IsLUB (frameRoot k '' {m | 2 ≤ m}) (rate k) := by
  have hc := codes_of_maps hm
  have hf := ready_framed hs
  exact ⟨code_implies_growth hk hf.stacks hc,framed_growth hk hf hc,
    code_implies_supremum hk hf.stacks hc,framed_supremum hk hf hc⟩

end ConvexGrowth
