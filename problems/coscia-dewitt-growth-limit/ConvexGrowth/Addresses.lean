import ConvexGrowth.Capacity
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

/-! Address spaces for the two recovery maps, accounting for
different periods and family sizes at every record. -/
namespace ConvexGrowth

def Slots : List Block → Type
  | [] => Unit
  | a::L => Fin a.choices × Slots L

instance slotsFinite : (L : List Block) → Fintype (Slots L)
  | [] => inferInstanceAs (Fintype Unit)
  | a::L =>
    haveI := slotsFinite L
    inferInstanceAs (Fintype (Fin a.choices × Slots L))

def Address : List (List Block) → Type
  | [] => Empty
  | L::t => Slots L ⊕ Address t

instance addressFinite : (ls : List (List Block)) → Fintype (Address ls)
  | [] => inferInstanceAs (Fintype Empty)
  | L::t =>
    haveI := addressFinite t
    inferInstanceAs (Fintype (Slots L ⊕ Address t))

theorem card_slots (L : List Block) : Fintype.card (Slots L) = choices L := by
  induction L with
  | nil => exact Fintype.card_unit
  | cons a t ih =>
    change Fintype.card (Fin a.choices × Slots t) = a.choices * choices t
    rw [Fintype.card_prod,Fintype.card_fin,ih]

theorem card_address (ls : List (List Block)) :
    Fintype.card (Address ls) = (ls.map choices).sum := by
  induction ls with
  | nil => exact Fintype.card_empty
  | cons L t ih =>
    change Fintype.card (Slots L ⊕ Address t) = choices L + (t.map choices).sum
    rw [Fintype.card_sum,card_slots,ih]

variable {A : Block → Prop} {k r n m F P : ℕ}

theorem finiteCode_of_recovery (ls : List (List Block)) (hlen : ls.length^r ≤ 2^n)
    (hfits : ∀ L ∈ ls, Fits A r n L)
    (enc : ↥(LocalConvex.permutations k n) → Address ls)
    (dec : Address ls → List ℕ) (hinv : ∀ p, dec (enc p) = p.val) :
    FiniteCode A k r n := by
  refine ⟨ls,hlen,hfits,?_⟩
  have hh : Function.Injective enc := by
    intro x y he
    exact Subtype.ext (by rw [← hinv,← hinv,he])
  have := Fintype.card_le_of_injective enc hh
  simpa only [Fintype.card_coe,card_address,LocalConvex.count] using this

theorem repeatable_of_recovery (hm : 0 < m)
    (hv : ∀ b : ℕ, 0 < b → ∀ n : ℕ, P + m*(2*b) ≤ n →
      ∃ make : (Fin (2*b) → Fin F) → ↥(LocalConvex.permutations k n),
      ∃ read : ↥(LocalConvex.permutations k n) → Option (Fin (2*b) → Fin F),
      ∀ p, read (make p) = some p) : Repeatable k m F := by
  refine ⟨hm,P,?_⟩
  intro b hb n hn
  obtain ⟨make,read,h⟩ := hv b hb n hn
  have hh : Function.Injective make := by
    intro x y he
    exact Option.some.inj (by rw [← h,← h,he])
  simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,LocalConvex.count] using
    Fintype.card_le_of_injective make hh

end ConvexGrowth
