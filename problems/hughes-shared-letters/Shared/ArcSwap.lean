import Shared.First

/-!
A terminal exchange in a shortened excursion. An arbitrary base
suffix F extends the last run to the next true tag. Its letters
may be repeated in either source. If F is empty, the exchange
is necessarily exact.
-/

namespace Hughes.Gap.Shared

variable {α : Type} {x y : α} {l r m n : Mask α} {u v w s : List α} {a b : Bool}

theorem terminal_swap {d₀ f : List α} {k : Mask α}
    (ho : Optimal a b (l++k++(ink false f++r)))
    (hc : Neat (l++k++(ink false f++r)))
    (hl : tl a l = false) (hr : hd r b = true)
    (hu : ins l = u++d₀) (h₀ : d₀ ≠ [])
    (ht : Twin (ink true d₀++k)) (hh : hd k false = true) (hk : tl true k = false) :
    ∃ p e d, k = p++ink true e++ink false (d++e) ∧ e ≠ [] ∧ d ≠ [] ∧
      Swap a b (l++k++(ink false f++r)) (l++p++ink false (d++e++f)++ink true e++r) ∧
      (Optimal a b (l++p++ink false (d++e++f)++ink true e++r) ∨
        (f ≠ [] ∧ Saving false b (ink true e++r))) := by
  obtain ⟨p,e,d,rfl,he,hd',hprev,hz⟩ := ht.arc.tail (hd_ink h₀ _ _) hh hk
  have hp : tl a (l++p) = false := by
    rw [tl_append,hl,hprev]
  have hu' : ins (l++p) = (u++base (ink true d₀++p))++d := by
    simp [ins] at hu hz ⊢
    rw [hu,List.append_assoc,hz]
  let t := ink false f++r
  let z := l++(p++ink true e++ink false (d++e))++t
  have hn : (d++e).Nodup := by
    have hh := ht.nodup
    rw [ht.words] at hh
    apply nd_right (d:=base p)
    simpa [base] using hh
  have hz' : z = (l++p)++(ink true e++ink false (d++e++f))++r := by simp [z,t]
  change Optimal a b z at ho
  change Neat z at hc
  rw [hz'] at ho hc
  refine ⟨p,e,d,rfl,he,hd',?_,?_⟩
  · exact ⟨l++p,r,e,d++e++f,hz',by simp,he,by simp [hd'],hp,hr⟩
  · simpa only [List.append_assoc] using marked_swap ho hc hp hr hd' he hu' hn

end Hughes.Gap.Shared
