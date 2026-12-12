import StateMaximum.Success
import StateMaximum.Averaging
import StateMaximum.RankLower

/-!
Finite lower bound for the actual maximum. The real and integer
parameters in Regime are numerical only. The proof constructs a
single strict complete market and simultaneously counts its good
holder sets without any independence assumption between the sets.
-/

open Finset StableMatching StableMatching.Market
open scoped Classical
noncomputable section

namespace StateMaximum.RandomBlock
variable {n h b m t T w : ℕ}

/-- A denominator-free lower inequality. The paper gives elementary
parameter choices for all sufficiently large h. -/
theorem finite_lower (hn : h ≤ n) (reg : Regime h b m t T w) :
    let E := (n-h) * (h-(b+m)+w)
    ∃ I : Market n, n.choose h * (b^E * h^(n-h)) ≤ 4 * ((b+1)^E * I.states.card) := by
  let F := (univ : Finset (Agent n)).powersetCard h
  let G := fun H => Good (T := T) hn H b m w
  have hh : ∀ H ∈ F, Fintype.card (Cases n h T) ≤ 4 * (univ.filter (G H)).card := by
    intro H hH
    have hc := (mem_powersetCard.mp hH).2
    have hp : H.Nonempty := card_pos.mp (by rw [hc]; exact reg.positive)
    obtain ⟨p,hp⟩ := hp
    let A : Plan n h b T := ⟨hn,reg.positive,H,hc,p,hp⟩
    exact A.many_good reg
  obtain ⟨x,hx⟩ := averaging F G 4 hh
  have hc : F.card = n.choose h := by simp [F,card_powersetCard]
  rw [hc] at hx
  let L := F.filter (fun H => G H x)
  have he : b + m ≤ (block hn).card := by rw [block_card]; exact reg.cap
  have hp := (base x).ranked_lower L (initial hn (rows x)) he
    (t := (n-h)*w) (fun _ hm => (mem_filter.mp hm).2)
  dsimp only at hp
  rw [block_card,← mul_add] at hp
  refine ⟨(base x).ranked b,?_⟩
  refine le_trans (Nat.mul_le_mul_right _ hx) ?_
  rw [mul_assoc]
  exact Nat.mul_le_mul_left 4 hp

end StateMaximum.RandomBlock
