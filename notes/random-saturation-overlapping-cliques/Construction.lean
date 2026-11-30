import Mathlib

namespace RandomSaturation48

abbrev Vertex (m : ℕ) := Fin (m + 7)

abbrev tipU (m : ℕ) : Vertex m := ⟨0, by omega⟩
abbrev tipV (m : ℕ) : Vertex m := ⟨1, by omega⟩
abbrev midW (m : ℕ) : Vertex m := ⟨2, by omega⟩
abbrev endZ (m : ℕ) : Vertex m := ⟨3, by omega⟩

/-- The directed edge list for the pattern with two overlapping `(m+4)`-cliques. -/
def directed (m : ℕ) (i j : Vertex m) : Prop :=
  i.val < j.val ∧ ((4 ≤ j.val ∧ (i.val < 2 ∨ 4 ≤ i.val)) ∨
    (j.val = 2 ∧ i.val ≤ 1) ∨ (j.val = 3 ∧ (i.val = 0 ∨ i.val = 2)))

def pattern (m : ℕ) : SimpleGraph (Vertex m) := SimpleGraph.fromRel (directed m)

/-- The distinguished edge `v-w` lies in no triangle. -/
theorem distinguished_edge (m : ℕ) :
    (pattern m).Adj (tipV m) (midW m) ∧
    ∀ t, ¬ ((pattern m).Adj (tipV m) t ∧ (pattern m).Adj (midW m) t) := by
  constructor
  · simp [pattern, SimpleGraph.fromRel_adj, directed, tipV, midW, Fin.ext_iff]
  · intro t
    simp only [pattern, SimpleGraph.fromRel_adj, directed, tipV, midW]
    dsimp
    omega

variable {m : ℕ} {V : Type*}

/-- `D` maps to a clique and both tips are adjacent to all of it. -/
structure TipClique (G : SimpleGraph V) (f : Vertex m ↪ V) : Prop where
  clique : ∀ i j, 4 ≤ i.val → 4 ≤ j.val → i ≠ j → G.Adj (f i) (f j)
  tipU_adj : ∀ i, 4 ≤ i.val → G.Adj (f (tipU m)) (f i)
  tipV_adj : ∀ i, 4 ≤ i.val → G.Adj (f (tipV m)) (f i)

theorem TipClique.mono {H G : SimpleGraph V} {f : Vertex m ↪ V}
    (t : TipClique H f) (h : H ≤ G) : TipClique G f where
  clique i j hi hj hij := h (t.clique i j hi hj hij)
  tipU_adj i hi := h (t.tipU_adj i hi)
  tipV_adj i hi := h (t.tipV_adj i hi)

/-- The specified edges on distinct images give an actual non-induced copy. -/
theorem contains_of_edges (G : SimpleGraph V) (f : Vertex m ↪ V)
    (t : TipClique G f)
    (huw : G.Adj (f (tipU m)) (f (midW m)))
    (hvw : G.Adj (f (tipV m)) (f (midW m)))
    (huz : G.Adj (f (tipU m)) (f (endZ m)))
    (hwz : G.Adj (f (midW m)) (f (endZ m))) :
    SimpleGraph.IsContained (pattern m) G := by
  have forward (i j : Vertex m) (h : directed m i j) : G.Adj (f i) (f j) := by
    rcases h with ⟨hij, ⟨hj, hi | hi⟩ | ⟨hj, hi⟩ | ⟨hj, hi | hi⟩⟩
    · have htip : i = tipU m ∨ i = tipV m := by
        simp only [Fin.ext_iff, tipU, tipV]
        omega
      rcases htip with rfl | rfl
      · exact t.tipU_adj j hj
      · exact t.tipV_adj j hj
    · exact t.clique i j hi hj (fun h => (Nat.ne_of_lt hij) (congrArg Fin.val h))
    · have hj' : j = midW m := Fin.ext hj
      have hi' : i = tipU m ∨ i = tipV m := by
        simp only [Fin.ext_iff, tipU, tipV]
        omega
      rcases hi' with rfl | rfl <;> subst j
      · exact huw
      · exact hvw
    · have hi' : i = tipU m := Fin.ext hi
      have hj' : j = endZ m := Fin.ext hj
      simpa only [hi', hj'] using huz
    · have hi' : i = midW m := Fin.ext hi
      have hj' : j = endZ m := Fin.ext hj
      simpa only [hi', hj'] using hwz
  refine ⟨⟨⟨f, ?_⟩, f.injective⟩⟩
  intro i j hij
  rcases (SimpleGraph.fromRel_adj _ _ _).mp hij with ⟨_, h | h⟩
  · exact forward i j h
  · exact (forward j i h).symm

private theorem retained {H : SimpleGraph V} {a b x y : V} (h : H.Adj x y) :
    (H ⊔ SimpleGraph.edge a b).Adj x y := Or.inl h

private theorem inserted {H : SimpleGraph V} {a b : V} (h : a ≠ b) :
    (H ⊔ SimpleGraph.edge a b).Adj a b :=
  Or.inr ((SimpleGraph.edge_adj ..).mpr ⟨Or.inl ⟨rfl, rfl⟩, h⟩)

/-- The triangle `u-w-z` and the common clique at `u,v` close the external pair `v-w`. -/
theorem external_pair_closes (H : SimpleGraph V) (f : Vertex m ↪ V)
    (t : TipClique H f)
    (huw : H.Adj (f (tipU m)) (f (midW m)))
    (huz : H.Adj (f (tipU m)) (f (endZ m)))
    (hwz : H.Adj (f (midW m)) (f (endZ m))) :
    SimpleGraph.IsContained (pattern m)
      (H ⊔ SimpleGraph.edge (f (tipV m)) (f (midW m))) := by
  apply contains_of_edges _ f (t.mono le_sup_left) (retained huw) _ (retained huz) (retained hwz)
  exact inserted (f.injective.ne (by simp [tipV, midW, Fin.ext_iff]))

/-- For the internal-pair certificate the marked edge is `u-z`. -/
theorem internal_pair_closes (H : SimpleGraph V) (f : Vertex m ↪ V)
    (t : TipClique H f)
    (huw : H.Adj (f (tipU m)) (f (midW m)))
    (hvw : H.Adj (f (tipV m)) (f (midW m)))
    (hwz : H.Adj (f (midW m)) (f (endZ m))) :
    SimpleGraph.IsContained (pattern m)
      (H ⊔ SimpleGraph.edge (f (tipU m)) (f (endZ m))) := by
  apply contains_of_edges _ f (t.mono le_sup_left) (retained huw) (retained hvw) _ (retained hwz)
  exact inserted (f.injective.ne (by simp [tipU, endZ, Fin.ext_iff]))

end RandomSaturation48



namespace RandomSaturation48

private theorem large_neighbor {m : ℕ} (i j : Vertex m)
    (hi : i.val < 2 ∨ 4 ≤ i.val) (hj : 4 ≤ j.val) (hne : i ≠ j) : (pattern m).Adj i j := by
  simp only [pattern, SimpleGraph.fromRel_adj, directed, ne_eq, Fin.ext_iff] at *
  omega

private theorem three_have_edge {m : ℕ} (a b c : Vertex m)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (pattern m).Adj a b ∨ (pattern m).Adj a c ∨ (pattern m).Adj b c := by
  let inTriangle := fun x : Vertex m => x.val = 0 ∨ x.val = 2 ∨ x.val = 3
  have forward (i j : Vertex m) (hij : i.val < j.val) (h : inTriangle i ↔ inTriangle j) :
      directed m i j := by
    dsimp only [inTriangle, directed] at *
    omega
  have same (i j : Vertex m) (hne : i ≠ j) (h : inTriangle i ↔ inTriangle j) :
      (pattern m).Adj i j := by
    apply (SimpleGraph.fromRel_adj _ _ _).2
    refine ⟨hne, ?_⟩
    rcases lt_or_gt_of_ne (fun eq => hne (Fin.ext eq)) with hlt | hgt
    · exact Or.inl (forward i j hlt h)
    · exact Or.inr (forward j i hgt h.symm)
  have choice : (inTriangle a ↔ inTriangle b) ∨ (inTriangle a ↔ inTriangle c) ∨
      (inTriangle b ↔ inTriangle c) := by tauto
  rcases choice with h | h | h
  · exact Or.inl (same a b hab h)
  · exact Or.inr (Or.inl (same a c hac h))
  · exact Or.inr (Or.inr (same b c hbc h))

variable {V I : Type*} {H : SimpleGraph V} {m : ℕ}

/-- Matching between each pair of groups makes the third vertex of any triangle local
whenever two vertices of the triangle are in the same group. -/
def GroupMatching (H : SimpleGraph V) (group : V → I) : Prop :=
  ∀ a b x, a ≠ b → group a = group b → H.Adj x a → H.Adj x b → group x = group a

def CrossColoring (H : SimpleGraph V) (group : V → I) (color : V → Fin 3) : Prop :=
  ∀ a b, group a ≠ group b → H.Adj a b → color a ≠ color b

private theorem four_local (g : V → I) (c : V → Fin 3)
    (hm : GroupMatching H g) (hc : CrossColoring H g c)
    (a b d e : V) (ab : H.Adj a b) (ad : H.Adj a d) (ae : H.Adj a e)
    (bd : H.Adj b d) (be : H.Adj b e) (de : H.Adj d e) : g a = g b ∧ g a = g d ∧ g a = g e := by
  have rep : g a = g b ∨ g a = g d ∨ g a = g e ∨ g b = g d ∨ g b = g e ∨ g d = g e := by
    by_contra! h
    obtain ⟨ab',ad',ae',bd',be',de'⟩ := h
    have e1 := hc a b ab' ab
    have e2 := hc a d ad' ad
    have e3 := hc a e ae' ae
    have e4 := hc b d bd' bd
    have e5 := hc b e be' be
    have e6 := hc d e de' de
    simp only [ne_eq,Fin.ext_iff] at e1 e2 e3 e4 e5 e6
    omega
  rcases rep with heq | heq | heq | heq | heq | heq
  · exact ⟨heq, (hm a b d ab.ne heq ad.symm bd.symm).symm,
      (hm a b e ab.ne heq ae.symm be.symm).symm⟩
  · exact ⟨(hm a d b ad.ne heq ab.symm bd).symm, heq,
      (hm a d e ad.ne heq ae.symm de.symm).symm⟩
  · exact ⟨(hm a e b ae.ne heq ab.symm be).symm,
      (hm a e d ae.ne heq ad.symm de).symm, heq⟩
  · have h1 := hm b d a bd.ne heq ab ad
    have h2 := hm b d e bd.ne heq be.symm de.symm
    exact ⟨h1, h1.trans heq, h1.trans h2.symm⟩
  · have h1 := hm b e a be.ne heq ab ae
    have h2 := hm b e d be.ne heq bd.symm de
    exact ⟨h1, h1.trans h2.symm, h1.trans heq⟩
  · have h1 := hm d e a de.ne heq ad ae
    have h2 := hm d e b de.ne heq bd be
    exact ⟨h1.trans h2.symm, h1, h1.trans heq⟩

private abbrev d0 (m : ℕ) : Vertex m := ⟨4, by omega⟩
private abbrev d1 (m : ℕ) : Vertex m := ⟨5, by omega⟩
private abbrev d2 (m : ℕ) : Vertex m := ⟨6, by omega⟩

theorem copy_in_one_group (group : V → I) (color : V → Fin 3)
    (hm : GroupMatching H group) (hc : CrossColoring H group color)
    (f : SimpleGraph.Copy (pattern m) H) : ∃ j, ∀ i, group (f i) = j := by
  let u := tipU m
  let v := tipV m
  let w := midW m
  let z := endZ m
  let a := d0 m
  let b := d1 m
  let d := d2 m
  have ha : 4 ≤ a.val := show 4 ≤ 4 by decide
  have hb : 4 ≤ b.val := show 4 ≤ 5 by decide
  have hd : 4 ≤ d.val := show 4 ≤ 6 by decide
  have hu : u.val < 2 := show 0 < 2 by decide
  have hv : v.val < 2 := show 1 < 2 by decide
  have edge (i j : Vertex m) (h : (pattern m).Adj i j) : H.Adj (f i) (f j) :=
    f.toHom.map_rel h
  have cab : H.Adj (f a) (f b) := edge _ _ (large_neighbor _ _ (Or.inr ha) hb (by simp [a,b,d0,d1,Fin.ext_iff]))
  have cad : H.Adj (f a) (f d) := edge _ _ (large_neighbor _ _ (Or.inr ha) hd (by simp [a,d,d0,d2,Fin.ext_iff]))
  have cbd : H.Adj (f b) (f d) := edge _ _ (large_neighbor _ _ (Or.inr hb) hd (by simp [b,d,d1,d2,Fin.ext_iff]))
  have tz (t : Vertex m) (ht : t.val < 2) (s : Vertex m) (hs : 4 ≤ s.val) : H.Adj (f t) (f s) :=
    edge _ _ (large_neighbor _ _ (Or.inl ht) hs (by simp only [ne_eq,Fin.ext_iff]; omega))
  obtain ⟨hua,hub,_⟩ := four_local group color hm hc (f u) (f a) (f b) (f d)
    (tz u hu a ha) (tz u hu b hb) (tz u hu d hd) cab cad cbd
  have gAB : group (f a) = group (f b) := hua.symm.trans hub
  have in_group (s : Vertex m) (sa : H.Adj (f s) (f a)) (sb : H.Adj (f s) (f b)) :
      group (f s) = group (f a) := hm _ _ _ cab.ne gAB sa sb
  have hV := in_group v (tz v hv a ha) (tz v hv b hb)
  have hwu : H.Adj (f w) (f u) := edge _ _ (by simp [pattern, SimpleGraph.fromRel_adj, directed, w,u,midW,Fin.ext_iff])
  have hwv : H.Adj (f w) (f v) := edge _ _ (distinguished_edge m).1.symm
  have hzu : H.Adj (f z) (f u) := edge _ _ (by simp [pattern, SimpleGraph.fromRel_adj, directed, z,u,endZ,Fin.ext_iff])
  have hzw : H.Adj (f z) (f w) := edge _ _ (by simp [pattern, SimpleGraph.fromRel_adj, directed, z,w,midW,endZ,Fin.ext_iff])
  have hUV : f u ≠ f v := f.injective.ne (by simp [u,v])
  have hW := hm _ _ _ hUV (hua.trans hV.symm) hwu hwv
  have hZ := hm _ _ _ hwu.ne.symm hW.symm hzu hzw
  refine ⟨group (f a), ?_⟩
  intro i
  by_cases hi : 4 ≤ i.val
  · by_cases h1 : i = a
    · simp [h1]
    by_cases h2 : i = b
    · simpa [h2] using gAB.symm
    exact in_group i (edge _ _ (large_neighbor _ _ (Or.inr hi) ha h1))
      (edge _ _ (large_neighbor _ _ (Or.inr hi) hb h2))
  · have cases : i = u ∨ i = v ∨ i = w ∨ i = z := by
      simp only [u,v,w,z,tipU,tipV,midW,endZ,Fin.ext_iff]
      omega
    rcases cases with rfl | rfl | rfl | rfl
    · exact hua
    · exact hV
    · exact hW.trans hua
    · exact hZ.trans hua

/-- A split group has at most `m+4` cover vertices, while the whole pattern requires `m+5`. -/
theorem no_copy_of_group_covers (group : V → I) (color : V → Fin 3)
    (hm : GroupMatching H group) (hc : CrossColoring H group color)
    (covers : ∀ j, ∃ C : Finset V, C.card ≤ m + 4 ∧
      ∀ a b, group a = j → group b = j → H.Adj a b → a ∈ C ∨ b ∈ C) :
    ¬ SimpleGraph.IsContained (pattern m) H := by
  classical
  rintro ⟨f⟩
  obtain ⟨j, hj⟩ := copy_in_one_group group color hm hc f
  obtain ⟨C, hC, hcover⟩ := covers j
  let inside : Finset (Vertex m) := Finset.univ.filter fun i => f i ∈ C
  have sizeIn : inside.card ≤ C.card := Finset.card_le_card_of_injOn f
    (fun i hi => (Finset.mem_filter.mp hi).2) f.injective.injOn
  have many : 2 < (Finset.univ \ inside).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨a,b,c,ha,hb,hc',hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp many
  have outside (i : Vertex m) (hi : i ∈ Finset.univ \ inside) : f i ∉ C := by
    simpa [inside] using (Finset.mem_sdiff.mp hi).2
  have impossible (i k : Vertex m) (hi : i ∈ Finset.univ \ inside) (hk : k ∈ Finset.univ \ inside)
      (he : (pattern m).Adj i k) : False :=
    (hcover _ _ (hj i) (hj k) (f.toHom.map_rel he)).elim (outside i hi) (outside k hk)
  rcases three_have_edge a b c hab hac hbc with h | h | h
  · exact impossible a b ha hb h
  · exact impossible a c ha hc' h
  · exact impossible b c hb hc' h

end RandomSaturation48


#print axioms RandomSaturation48.external_pair_closes
#print axioms RandomSaturation48.internal_pair_closes
#print axioms RandomSaturation48.copy_in_one_group
#print axioms RandomSaturation48.no_copy_of_group_covers
