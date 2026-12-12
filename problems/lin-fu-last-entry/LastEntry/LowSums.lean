import LastEntry.LowCut

/-! Sum over the unique cut, with a second identity for appending a
prescribed entry. -/

noncomputable section
namespace LastEntry
open PoweredCatalan Finset
open scoped Classical

variable {x i n : ℕ} {p s : Word}

abbrev Pack := (_i : ℕ) × (Word × Word)

def packs (x n : ℕ) := (range (n+1)).sigma fun i =>
    ledge x i ×ˢ upperPart x i (n-i)

theorem mem_packs : (⟨i,p,s⟩ : Pack) ∈ packs x n ↔
    i ≤ n ∧ p ∈ ledge x i ∧ s ∈ upperPart x i (n-i) := by
  simp [packs,Nat.lt_succ_iff]

theorem low_sum (x n : ℕ) (f : Word → ℤ) :
    ∑ w ∈ vinc (x+1+n), f w =
      ∑ i ∈ range (n+1), ∑ p ∈ ledge x i, ∑ s ∈ upperPart x i (n-i), f (p++s) := by
  symm
  trans ∑ a ∈ packs x n, f (a.2.1 ++ a.2.2)
  · rw [packs,sum_sigma]
    simp only [sum_product]
  apply sum_bij (fun a _ => a.2.1 ++ a.2.2)
  · rintro ⟨i,p,s⟩ h
    obtain ⟨hi,hp,hs⟩ := mem_packs.mp h
    exact low_join hp hs hi
  · rintro ⟨i,p,s⟩ h ⟨j,u,v⟩ g he
    obtain ⟨_,hp,hs⟩ := mem_packs.mp h
    obtain ⟨_,hu,hv⟩ := mem_packs.mp g
    rw [mem_ledge] at hp hu
    rw [mem_upper] at hs hv
    obtain ⟨rfl,rfl⟩ := low_unique hp.2.2.2 hs.2.2.1 hu.2.2.2 hv.2.2.1 he
    rw [show i = j by omega]
  · intro w hw
    obtain ⟨i,hi,p,hp,s,hs,rfl⟩ := low_split hw
    exact ⟨⟨i,p,s⟩,mem_packs.mpr ⟨hi,hp,hs⟩,rfl⟩
  · intros; rfl

theorem ends_sum (x m : ℕ) (hx : x ≤ m) (f : Word → ℤ) :
    ∑ w ∈ endsAt x (m+1), f w =
      ∑ p ∈ vinc m, if No120 (p++[x]) then f (p++[x]) else 0 := by
  have he : endsAt x (m+1) =
      ((vinc m).filter fun p => No120 (p++[x])).image (· ++ [x]) := by
    ext w
    rw [mem_ends,mem_vinc,mem_image]
    induction w using List.reverseRecOn with
    | nil => simp
    | append_singleton w a _ =>
      rw [List.getLastD_concat,List.length_append,List.length_singleton,bound_append,Nat.zero_add]
      constructor
      · rintro ⟨⟨hl,⟨hb,_⟩,hn⟩,hal⟩
        subst a
        have hw : No120 w := by
          rw [no120_spec]
          intro p a b s h g i hi
          exact (no120_spec _).mp hn p a b (s++[x])
            (by rw [h,List.append_assoc]; rfl) g i (List.mem_append_left _ hi)
        exact ⟨w,mem_filter.mpr ⟨mem_vinc.mpr ⟨by omega,hb,hw⟩,hn⟩,rfl⟩
      · rintro ⟨p,hp,e⟩
        have ex := congrArg (fun w : Word => w.getLastD 0) e
        simp only [List.getLastD_concat] at ex
        subst a
        have ep := List.append_cancel_right e
        subst w
        obtain ⟨hv,hn⟩ := mem_filter.mp hp
        obtain ⟨hl,hb,_⟩ := mem_vinc.mp hv
        exact ⟨⟨by omega,⟨hb,by simp [Bound,hl,hx]⟩,hn⟩,rfl⟩
  rw [he,sum_image, sum_filter]
  intro a _ b _ he
  exact List.append_cancel_right he

end LastEntry
