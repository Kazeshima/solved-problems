import NoGap.Rigid

/-!
# Sharpness of the transition condition

The source coordinates at every change of letter are representation
independent precisely when the two words have disjoint transitions.
-/

namespace Hughes.Gap
variable {α : Type} {u v : List α}

def RigidCuts (u v : List α) :=
  ∀ (l r m n : Mask α) (x y : α),
    Same (l++r) (m++n) → ins (l++r) = u → base (l++r) = v →
    showWord l = showWord m → (showWord l.reverse).head? = some x →
    (showWord r).head? = some y → x ≠ y → ins l = ins m ∧ base l = base m

theorem rigid_cuts_iff : RigidCuts u v ↔ Apart u v := by
  constructor
  · intro h x y hu hv
    obtain ⟨a,b,rfl⟩ := hu
    obtain ⟨c,d,rfl⟩ := hv
    apply Classical.byContradiction
    intro hn
    let p := ink true a++ink false c
    let q := ink true b++ink false d
    let l := p++[(true,x)]
    let m := p++[(false,x)]
    let r := (true,y)::(false,x)::(false,y)::q
    let n := (false,y)::(true,x)::(true,y)::q
    have hh : Same (l++r) (m++n) := by
      constructor <;> simp [l,m,r,n,ins,base]
    have he := h l r m n x y hh (by simp [l,r,p,q,ins]) (by simp [l,r,p,q,base])
      (by simp [l,m]) (by simp [l]) rfl hn
    have := congrArg List.length he.1
    simp [l,m,ins] at this
  · intro hd l r m n x y h hu hv hw hx hy hne
    obtain ⟨a,b,he,ha,_⟩ := h.split (by rw [hu,hv]; exact hd) hx hy hne
    have ht := congrArg List.length (hw.symm.trans ha.word)
    simp at ht
    obtain rfl := List.append_inj_left he ht
    exact ⟨ha.left,ha.right⟩

end Hughes.Gap
