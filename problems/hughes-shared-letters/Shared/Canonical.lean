import Shared.Restore

/-!
The only difficult orientation. Two consecutive false labels in
a least-cost representation replace a false and a true label in
the given mask. An interpolation is needed only for a sharp jump.
-/

namespace Hughes.Gap.Shared

variable {α : Type} {x y : α} {l r m n : Mask α} {u v w s : List α} {a b : Bool}

theorem twin_bridge {p q t : Mask α}
    (ht : Twin ((true,y)::t)) (hl : Same l p) (hr : Same r q)
    (hc : Neat (l++(false,x)::(true,y)::(t++r)))
    (hs : Same (l++(false,x)::(true,y)::(t++r))
      (p++(false,x)::(false,y)::(flip t++q)))
    (ho : Optimal a b (p++(false,x)::(false,y)::(flip t++q))) :
    Bridge a b false (l++(false,x)::(true,y)::(t++r)) (l++(true,y)::(false,x)::(t++r)) := by
  let L := l++[(true,y),(false,x)]
  let P := p++[(true,y),(false,x)]
  have he : Same L P := same_app hl (same_refl _)
  have he' : Same (l++(true,y)::(false,x)::(t++r)) (p++(true,y)::(false,x)::(t++q)) := by
    simpa [L,P] using same_app he (same_app (same_refl t) hr)
  unfold Bridge
  rw [min_eq hs ho,min_same he']
  by_cases hk : minWalk a b (p++(true,y)::(false,x)::(t++q)) ≤
      walk a (p++(false,x)::(false,y)::(flip t++q)) b + 2
  · exact Or.inl hk
  obtain ⟨hb,hw,hh,hk',hq⟩ := restore ht (Nat.lt_of_not_ge hk)
  right
  refine ⟨(optimal_iff.mp hb).trans hw,?_⟩
  have hc' : Neat (l++(true,y)::(false,x)::(t++r)) := by simpa [Neat,ins,base] using hc
  have hc'' : Neat (P++t++(ink false []++q)) := by simpa [P] using neat_same hc' he'
  have hb' : Optimal a b (P++t++(ink false []++q)) := by simpa [P] using hb
  obtain ⟨w,e,d,ht',he₀,hd₀,hc₁,hc'₂⟩ := terminal_swap hb' hc'' (by simp [P])
    hq (u:=ins p) (d₀:=[y]) (by simp [P,ins]) (by simp) ht hh hk'
  have hc₂ := hc'₂.resolve_right (fun k => k.1 rfl)
  let z := ink false (d++e)++ink true e
  refine ⟨L++w++z++r,?_,?_⟩
  · exact ⟨L++w,r,d++e,e,by simp [ht',L],by simp [z],by simp [hd₀],he₀⟩
  · have hs' : Same (L++w++z++r) (P++w++ink false (d++e++[])++ink true e++q) := by
      simpa only [z,List.append_nil,List.append_assoc] using
        same_app (same_app (same_app he (same_refl w)) (same_refl z)) hr
    rw [min_eq hs' hc₂]
    have := hc₁.cost
    simp only [P,List.append_assoc,List.cons_append,List.nil_append,ink_nil] at this
    simp only [P,List.append_assoc,List.cons_append,List.nil_append]
    omega

theorem canonical {p q : Mask α}
    (hxy : x ≠ y)
    (hc : Neat (l++(false,x)::(true,y)::r))
    (hs : Same (l++(false,x)::(true,y)::r) (p++(false,x)::(false,y)::q))
    (ho : Optimal a b (p++(false,x)::(false,y)::q))
    (hlen : l.length = p.length) :
    Bridge a b false (l++(false,x)::(true,y)::r) (l++(true,y)::(false,x)::r) := by
  have hs' : Same ((l++[(false,x)])++(true,y)::r) ((p++[(false,x)])++(false,y)::q) := by
    simpa using hs
  have hc' : Neat ((l++[(false,x)])++(true,y)::r) := by simpa using hc
  obtain ⟨hl,hr⟩ := barrier hs' hc' hxy hlen
  rcases pull_or_twin hr hc'.post with ⟨s,t,he,k⟩|⟨t,r',q',rfl,rfl,ht,k⟩
  · exact Or.inl (pull_bridge hl he k ho hs)
  · exact twin_bridge ht hl k hc hs ho

end Hughes.Gap.Shared
