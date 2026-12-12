import Separation.Word
import Separation.Roots
import Separation.Mask

/-!
# Classification for commuting separators

A commuting pair P,Q determines a primitive T. The trace theorem
applied twice forces ab and bc to be powers of the same T.
-/

namespace Hughes.Separation
variable {α : Type} {L a P b Q c R : List α}

def Common (a P b Q c : List α) :=
  ∃ (T : List α) (h j k l : Nat), P=copies T k ∧ Q=copies T l ∧ Family T a b c h j k l

theorem Common.original (h : Common a P b Q c) (L R : List α) :
    FourDegrees L a P b Q c R 1 1 1 1 := by
  obtain ⟨_,_,_,_,_,rfl,rfl,hf⟩ := h
  exact hf.original_vector L R

theorem minimum.classify (hw : minimum L a P b Q c R) (hPQ : P++Q=Q++P)
    (hbad : FourDegrees L a P b Q c R 1 1 1 1) :
    Common a P b Q c := by
  obtain ⟨ha,hb,hc,hp,hq⟩ := hw.positive
  obtain ⟨haP,_,hcQ⟩ := hw.noncommuting
  obtain ⟨T,ht,k,hk,hP,hroot⟩ := root_commuting hp
  obtain ⟨l,hQ⟩ := hroot Q hPQ.symm
  have hl : 0<l := by
    cases l with
    | zero => simp [hQ] at hq
    | succ l => omega
  have h₁ : (a++b)++T=T++(a++b) ∨ c++T=T++c := by
    apply two_powers (L:=L++P) (R:=R) (A:=L) (B:=R) ht.1 hl hk
    · simpa only [←hQ,List.append_assoc] using hbad.first_left.2.1
    · rw [Nat.add_comm l k,copies_add,←hP,←hQ]
      simpa only [List.append_assoc] using hbad.first_right.2.1
  have h₂ : a++T=T++a ∨ (b++c)++T=T++(b++c) := by
    apply two_powers (L:=L) (R:=Q++R) (A:=L) (B:=R) ht.1 hk hl
    · simpa only [←hP,List.append_assoc] using hbad.second_right.2.1
    · rw [copies_add,←hP,←hQ]
      simpa only [List.append_assoc] using hbad.second_left.2.1
  have hab := h₁.resolve_right (fun h => hcQ (by rw [hQ]; exact commute_copies h l))
  have hbc := h₂.resolve_left (fun h => haP (by rw [hP]; exact commute_copies h k))
  obtain ⟨h,h₃⟩ := hroot (a++b) (by rw [hP]; exact commute_copies hab k)
  obtain ⟨j,h₄⟩ := hroot (b++c) (by rw [hP]; exact commute_copies hbc k)
  exact ⟨T,h,j,k,l,hP,hQ,ht,⟨ha,hb,hc,hk,hl⟩,h₃,h₄⟩

theorem commuting_iff (hw : minimum L a P b Q c R) (hPQ : P++Q=Q++P) :
    FourDegrees L a P b Q c R 1 1 1 1 ↔ Common a P b Q c :=
  ⟨hw.classify hPQ,fun h => h.original L R⟩

end Hughes.Separation
