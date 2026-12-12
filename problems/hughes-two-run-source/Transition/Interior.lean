import Transition.Pin
import Transition.Choose

/-!
# Interior witnesses in both orientations

The two sides have all their charges protected by the cut.
In the base orientation their final native blocks share a single slot.
-/

namespace Hughes.Gap.Transition
variable {α : Type} {x y z : α} {a b d e f g i j k l n p q : Nat}
  {A B C D L R S T V W : List α} {m r : Mask α}

theorem tight_exact (h : Tight x L S p d) (h' : Tight y R T q e) (hk : 0 < d+e) :
    Exact (d+e) (run x p++run y q) (L++R.reverse) (S++T.reverse) := by
  refine exact_by_masks (by simpa using insert_concat h.slots (reverse_insert h'.slots)) hk
    (Nat.le_refl _) ?_
  intro m hm hb hw
  obtain ⟨a,b,rfl,ha,hb'⟩ := mask_split hw
  obtain ⟨h₁,h₂,h₃,h₄⟩ := pin h h' (A:=ins a) (B:=ins b) (V:=base a) (W:=base b)
    (by simpa [ins] using hm) (by simpa [base] using hb)
    (ha ▸ mask_weave a) (hb' ▸ mask_weave b)
  have he := h.pay h₁ h₃ ha
  have hf := h'.pay (m:=b.reverse)
    (by simpa [ins] using congrArg List.reverse h₂)
    (by simpa [base] using congrArg List.reverse h₄)
    (by simpa using congrArg List.reverse hb')
  rw [List.reverse_reverse] at hf
  have hg := (starts_mono a.reverse).1
  rw [starts_flip a x] at hg
  have := (starts_add a b false).1
  omega

theorem LastBlock.join (h : LastBlock d L A S) (h' : LastBlock e R B T) :
    Insert (d+e+1) (L++R.reverse) (A++B.reverse) (S++T.reverse) := by
  obtain ⟨l,s,u,rfl,rfl,he⟩ := h
  obtain ⟨r,t,v,rfl,rfl,hf⟩ := h'
  have hg := insert_concat (append_group he (u++v.reverse) []) (reverse_insert hf)
  simpa [show d+1+e=d+e+1 by omega] using hg

theorem guarded_exact (h : Guarded x L S p d) (h' : Guarded y R T q e) :
    Exact (d+e+1) (L++R.reverse) (run x p++run y q) (S++T.reverse) := by
  refine exact_by_masks (by simpa using h.endBlock.join h'.endBlock)
    (Nat.succ_pos _) (Nat.le_refl _) ?_
  intro m hm hb hw
  obtain ⟨a,b,rfl,ha,hb'⟩ := mask_split hw
  obtain ⟨_,hL⟩ := h.tight
  obtain ⟨_,hR⟩ := h'.tight
  obtain ⟨h₁,h₂,h₃,h₄⟩ := pin hL hR (A:=base a) (B:=base b)
    (V:=ins a) (W:=ins b) (by simpa [base] using hb) (by simpa [ins] using hm)
    (ha ▸ (mask_weave a).swap) (hb' ▸ (mask_weave b).swap)
  have he := h.pay a h₃ h₁ ha
  have hf := h'.pay b.reverse (by simpa [ins] using congrArg List.reverse h₄)
    (by simpa [base] using congrArg List.reverse h₂)
    (by simpa using congrArg List.reverse hb')
  rw [starts_flip b y] at hf
  have hg := (starts_mono b).2
  have := (starts_add a b false).1
  omega

/-- False means the two-run word is inserted. True means it is the base. -/
def Degree (side : Bool) (x y : α) (p q : Nat) (V : List α) (k : Nat) : Prop :=
  if side then Attained V (run x p++run y q) k else Attained (run x p++run y q) V k

def fee (side : Bool) : Nat := if side then 1 else 0

variable {side : Bool}

theorem Degree.flip (h : Degree side x y p q V k) : Degree side y x q p V.reverse k := by
  cases side
  · simp [Degree] at h ⊢
    simpa using h.reverse
  · simp [Degree] at h ⊢
    simpa using h.reverse

variable [DecidableEq α]

def Interior (side : Bool) (x y : α) (p q : Nat) (V : List α) (k : Nat) :=
  ∃ L R : List α, V=L++R ∧
    0 < other x L ∧ 0 < other y R ∧
    k+fee side ≤ min (p+fee side) (other x L) + min (q+fee side) (other y R)

theorem interior (hp : 0 < p) (hq : 0 < q) (hk : 2 ≤ k)
    (h : Interior side x y p q V k) : Degree side x y p q V k := by
  obtain ⟨L,R,rfl,hL,hR,ht⟩ := h
  cases side
  · simp [fee, Degree] at ht ⊢
    let d := min (k-1) (min p (other x L))
    let e := k-d
    obtain ⟨S,hS⟩ := Tight.make x L (by unfold d; omega : 0 < d) (by unfold d; omega : d ≤ p)
      (by unfold d; omega)
    obtain ⟨T,hT⟩ := Tight.make y R.reverse (by unfold e d; omega : 0 < e)
      (by unfold e d; omega : e ≤ q) (by rw [other_reverse]; unfold e d; omega)
    have h₀ : d+e=k := by unfold e d; omega
    exact ⟨_,by simpa [h₀] using tight_exact hS hT (by omega)⟩
  · simp [fee, Degree] at ht ⊢
    let d := min (k-1) (min p (other x L-1))
    let e := k-1-d
    obtain ⟨S,hS⟩ := guarded x L hp (by unfold d; omega : d ≤ p) (by unfold d; omega)
    obtain ⟨T,hT⟩ := guarded y R.reverse hq (by unfold e d; omega : e ≤ q)
      (by rw [other_reverse]; unfold e d; omega)
    have h₀ : d+e+1=k := by unfold e d; omega
    exact ⟨_,by simpa [h₀] using guarded_exact hS hT⟩

end Hughes.Gap.Transition
