import GaussianModel.Ramanujan.Variety.Koszul.Depth
import GaussianModel.Ramanujan.Variety.Koszul.Duality.DualisingSheaf
import GaussianModel.Ramanujan.Variety.Dimension.ClosedPoints
import GaussianModel.Ramanujan.Variety.Smooth.VectorBundle

namespace RamanujanBound.Variety
open CategoryTheory Filter

variable {k : Type} [Field k] {X : Variety k} {M N P : X.Mod} {h : X.G} {D : ℕ} {x : X.Point}

def Mod.DeepAt (M : X.Mod) (D : ℕ) (x : X.Point) : Prop := ∀ h, X.Ample h → ∀ g, ∀ i < D,
  ∃ s : X.Form, s.val ∉ x.ideal ∧ ∀ᶠ n : ℕ in atTop, ∀ c ∈ (M.H i).deg (g - n • h), s.val • c = 0

variable [X.Projective]

theorem Coherent.deepAt_iff (hM : X.Coherent M) : M.DeepAt D x ↔ ∀ i < D, Subsingleton (M.DualAt i x) := by
  refine ⟨fun H i hi => notMem_supp_iff_stalk.1 (Mod.notMem_supp_of_deg _ fun d f hf => ?_), fun H h hh g i hi => Duality.exists_form hM (H i hi) hh g⟩
  obtain ⟨h, hh⟩ := X.exists_ample
  obtain ⟨s, hs, z⟩ := H h hh 0 i hi
  obtain ⟨n, z, a, ha, hx⟩ := (z.and (hh x (-d - s.deg))).exists
  exact ⟨a * s.val, x.isPrime.mul_notMem hx hs, Mod.Functional.ext_deg (h := 0 - n • h) ((M.dualCohomology i).smul_mem (X.mul_mem ha s.mem rfl) hf)
    (zero_mem _) (by abel) fun c hc => by rw [Mod.Functional.lin_smul, mul_smul, z c hc]; simp⟩

theorem Coherent.deepAt_of_notMem (hM : X.Coherent M) (hx : x ∉ X.supp M) : M.DeepAt D x := hM.deepAt_iff.2 fun i _ => hM.subsingleton_dualAt hx i

theorem Coherent.exists_deep (hM : X.Coherent M) (hh : X.Ample h) (hx : ∀ x ∈ X.supp M, IsMax x → M.DeepAt D x) (g : X.G) :
    ∃ r : ℕ, M.Deep D h (g - r • h) := by
  let J (i r : ℕ) : Ideal X.A := ⨅ n ≥ r, (⊥ : Submodule X.A (M.H i)).colon ((M.H i).deg (g - n • h))
  have mem {i r a} : a ∈ J i r ↔ ∀ n ≥ r, ∀ c ∈ (M.H i).deg (g - n • h), a • c = 0 := by simp [J, Submodule.mem_colon]
  have H (i : Fin D) : ∀ᶠ r in atTop, X.irr ≤ (J i r).radical := by
    obtain ⟨_, s, hs, z⟩ := exists_forms_of_closed isClosed_univ (P := fun s : X.Form => ∀ᶠ r in atTop, s.val ∈ J i r) fun x _ => by
      obtain ⟨y, l, hy⟩ := x.exists_isMax
      obtain ⟨s, hs, z⟩ := (em _).elim (hx y · hy) hM.deepAt_of_notMem h hh g i i.2
      exact ⟨s, fun m => hs (l m), (eventually_forall_ge_atTop.2 z).mono fun _ => mem.2⟩
    exact (eventually_all.2 hs).mono fun r m => ((irr_le_radical_span s).2 (z · trivial)).trans <|
      Ideal.radical_mono (Ideal.span_le.2 (Set.range_subset_iff.2 m))
  obtain ⟨r, H⟩ := (eventually_all.2 H).exists
  obtain ⟨l, d⟩ := Mod.exists_deep_of_smul hh (Finset.univ.inf fun i : Fin D => J i r)
    ((Finset.le_inf fun i _ => H i).trans (map_finset_inf Ideal.radicalInfTopHom ..).ge) D (g - r • h)
  refine ⟨r + l, ?_⟩
  rw [add_smul, ← sub_sub]
  exact d M fun i hi n c hc a ha => mem.1 (Submodule.mem_finsetInf.1 ha ⟨i, hi⟩ (Finset.mem_univ _)) (r + n) (r.le_add_right n) c <| by
    rwa [add_smul, ← sub_sub]

theorem deepAt_O [IsRegularLocalRing x.Ring] (h : ringKrullDim x.Ring = D) : X.O.DeepAt D x := by
  obtain ⟨s, rfl, E, C⟩ := Duality.exists_cuts h
  exact C.coherent.deepAt_iff.2 (C.below E.mem)

end RamanujanBound.Variety
