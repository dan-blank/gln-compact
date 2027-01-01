import Functoriality.SmallRank.AutomorphicForms.PrimeRankBaseChange.SingleMember
/-! ## References
* Forms on U(2) from forms on the quaternion algebra: J.-P. Labesse and J. Schwermer, arXiv 1812.03033; K. Hiraga and H. Saito, On L-packets for inner forms of SL_n, Mem. AMS (2012) (seen only as quoted). -/
open CharactersWithLocalConditions AutomorphyLiftingStatement
open QuaternionJacquetLanglands (Const FactorsThroughDet Res FormsOfLevel₃ FormsOfOpenLevel bcI)
open UnitarySimilitudeShimura (KOs hk HeckeIndicator₂ SplitE GLw)
noncomputable section
namespace HilbertGaloisRepresentation.A
open SplitPlaceHeckeParameters
/-- Let `f`, a simultaneous eigenvector, be a sum of simultaneous eigenvectors. If `f` lies outside a submodule, so does a summand with the same eigenvalues as `f`. -/
theorem exists_summand_of_eigenvector {V ι κ : Type*} [AddCommGroup V] [Module ℂ V] (T : ι → Module.End ℂ V) {a : ι → ℂ} {f : V}
    (hf : ∀ i, T i f = a i • f) (S : Finset κ) (g : κ → V) (b : κ → ι → ℂ) (hg : ∀ p i, T i (g p) = b p i • g p) (h : ∑ p ∈ S, g p = f)
    (N : Submodule ℂ V) (hN : f ∉ N) : ∃ p ∈ S, b p = a ∧ g p ∉ N := by
  classical
  by_contra! H
  -- kill the summands with other eigenvalues one after the other
  have key : ∀ B : Finset κ, ∃ c : ℂ, c ≠ 0 ∧ ∃ e : κ → ℂ, c • f = ∑ p ∈ S, e p • g p ∧ ∀ p ∈ B, b p ≠ a → e p = 0 := by
    intro B
    induction B using Finset.induction_on with
    | empty => exact ⟨1, one_ne_zero, fun _ => 1, by simp [h], by simp⟩
    | insert q B _ ih =>
      obtain ⟨c, hc, e, h1, h2⟩ := ih
      by_cases hq : b q = a
      · exact ⟨c, hc, e, h1, fun p hp ne => (Finset.mem_insert.1 hp).elim (fun h => absurd (h ▸ hq) ne) fun h => h2 p h ne⟩
      · obtain ⟨i, hi⟩ := Function.ne_iff.1 hq
        refine ⟨(a i - b q i) * c, mul_ne_zero (sub_ne_zero.2 hi.symm) hc, fun p => (b p i - b q i) * e p, ?_, fun p hp ne => ?_⟩
        · have h3 := congrArg (fun x => T i x - b q i • x) h1
          simp only [map_sum, map_smul, hf, hg, Finset.smul_sum, smul_smul, ← Finset.sum_sub_distrib, ← sub_smul] at h3
          simpa only [sub_mul, mul_sub, mul_comm] using h3
        · rcases Finset.mem_insert.1 hp with rfl | hp
          · simp
          · simp [h2 p hp ne]
  obtain ⟨c, hc, e, h1, h2⟩ := key S
  refine hN ((N.smul_mem_iff hc).1 (h1 ▸ N.sum_mem fun p hp => ?_))
  by_cases hp' : b p = a
  · exact N.smul_mem _ (H p hp hp')
  · rw [h2 p hp hp', zero_smul]; exact N.zero_mem
variable {d : CMQuaternionData} {σ : Submodule ℂ (QuaternionJacquetLanglands.FiniteAdelicGL2 d.F → ℂ)} {χ : AutomorphicRepresentationsGL.Hecke d.K}
/-- If `σ` factors through the determinant, so do the forms it gives on the unitary group. -/
theorem det_of_factorsThroughDet (c : Const d.Q.Γ σ) (p : QuaternionJacquetLanglands.Pair σ χ) (h : FactorsThroughDet σ) {Φ} (hΦ : Φ ∈ Res d.C σ χ) : d.Det Φ := by
  intro g hg
  obtain ⟨hu, hm, ht, -⟩ := QuaternionJacquetLanglands.U.uRes d.F d.K d.C d.Q (UnitaryGroupElements.coe d) d.two σ χ c p
  obtain ⟨-, -, inj, fixd, -, -, u2, dec, -⟩ := QuaternionJacquetLanglands.U.hil d.F d.K d.C d.Q (UnitaryGroupElements.coe d) d.two
  obtain ⟨f, hf, e⟩ := (hm Φ).1 hΦ
  obtain ⟨x, z, hx, -⟩ := dec g
  have h1 := (u2 x z).1 (hx ▸ g.2)
  have sc : ∀ (A : Type) [CommRing A] (t : Aˣ), Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.scalar (Fin 2) t) = t * t := fun A _ t =>
    Units.ext (by simp [Matrix.GeneralLinearGroup.scalar, sq])
  have h2 : bcI d.F d.K (Matrix.GeneralLinearGroup.det x) * (z * z) = 1 := by
    have h3 : Matrix.GeneralLinearGroup.det g.1 = 1 := Units.ext hg
    rw [hx, map_mul, sc] at h3
    rw [← h3]
    exact congrArg (· * _) (Units.ext (RingHom.map_det _ _))
  have h3 : d.C.u z = z := mul_left_cancel (mul_left_cancel (h1.trans h2.symm))
  have h4 : d.C.u z⁻¹ = z⁻¹ := by rw [map_inv, h3]
  obtain ⟨t, ht1⟩ := (fixd z.val).1 (congrArg Units.val h3)
  obtain ⟨s, hs1⟩ := (fixd z⁻¹.val).1 (congrArg Units.val h4)
  have ts : t * s = 1 := inj (by rw [map_mul, ht1, hs1, map_one, z.mul_inv])
  let u : (AutomorphicRepresentationsGL.FiniteAdeles₄ d.F)ˣ := ⟨t, s, ts, by rw [mul_comm, ts]⟩
  have hz : bcI d.F d.K u = z := Units.ext ht1
  have inj' : Function.Injective (bcI d.F d.K) := Units.map_injective inj
  have hd : Matrix.GeneralLinearGroup.det (x * Matrix.GeneralLinearGroup.scalar (Fin 2) u) = 1 :=
    inj' (by rw [map_mul, sc, map_mul, map_mul, hz, h2, map_one])
  have e' := ht f Φ g (x * Matrix.GeneralLinearGroup.scalar (Fin 2) u) 1 e (by
    rw [hx, map_one, mul_one, map_mul]
    refine congrArg (_ * ·) (Units.ext ?_)
    ext i j
    rw [← hz]
    by_cases hij : i = j <;> simp [QuaternionJacquetLanglands.bc, QuaternionJacquetLanglands.bcI, Matrix.GeneralLinearGroup.scalar, hij])
  have h5 : χ.χ (1, d.C.u 1) = 1 := by rw [map_one]; exact p.1 1
  rw [h f hf _ (congrArg Units.val hd), h5, Units.val_one, inv_one, one_smul] at e'
  exact (hu f hf).unique e' e
/-- The eigenvalues of a form of rank two that does not factor through the determinant occur in a restriction from the quaternion algebra. -/
theorem quaternionic_eigenform {U f α} (e : d.IsHeckeEigenform U f α) (nd : ¬ d.Det f) : ∃ σ χ, Const d.Q.Γ σ ∧ QuaternionJacquetLanglands.Pair σ χ ∧
    ¬ FactorsThroughDet σ ∧ ∃ g ∈ Res d.C σ χ, d.IsHeckeEigenform U g α := by
  have kit := M.auxiliaryStatements_hold d
  let D : Submodule ℂ (d.Γ → ℂ) :=
    { carrier := {f | d.Det f}
      add_mem' := fun {a b} ha hb g hg => funext fun x => congrArg₂ (· + ·) (congrFun (ha g hg) x) (congrFun (hb g hg) x)
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun c a ha g hg => funext fun x => congrArg (c * ·) (congrFun (ha g hg) x) }
  obtain ⟨-, hsp⟩ := QuaternionJacquetLanglands.U.uSpan d.F d.K d.C d.Q (UnitaryGroupElements.coe d) d.two
  have hSF : FormsOfOpenLevel d.Δ ℂ ≤ FormsOfLevel₃ d.Δ ℂ ⊥ := iSup₂_le fun K _ f hf => UnitaryGroupElements.sk_mono d bot_le hf
  have hle : FormsOfLevel₃ d.Δ ℂ U ≤ FormsOfOpenLevel d.Δ ℂ := le_iSup₂ (f := fun (K : Subgroup d.Γ)
    (_ : K ∈ {K : Subgroup d.Γ | IsOpen (K : Set d.Γ)}) => FormsOfLevel₃ d.Δ ℂ K) U e.oc.1
  have hf := hsp U (fun _ => 1) (FormsOfLevel₃ d.Δ ℂ U) e.oc.2 (fun Φ => ⟨fun h => ⟨hle h, fun k hk x => by rw [one_mul]; exact h.2 k hk x⟩,
    fun h => ⟨(hSF h.1).1, fun k hk x => by rw [h.2 k hk x, one_mul]⟩⟩) e.mem
  obtain ⟨g, hg, hs⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 hf
  choose β hβ using fun p : {p : Submodule ℂ (QuaternionJacquetLanglands.FiniteAdelicGL2 d.F → ℂ) × AutomorphicRepresentationsGL.Hecke d.K //
    Const d.Q.Γ p.1 ∧ QuaternionJacquetLanglands.Pair p.1 p.2} => par_ex kit (pc QuaternionJacquetLanglands.U.uRes p.2.1 p.2.2)
  let I := {q : Σ w : Pl d.K, (GLw w 2 →* d.Γ) // SplitE d.E₀ q.1 ∧ d.At U q.2 (KOs q.1 2)}
  choose t ht hp using fun q : I => (e.eig q.1.1 q.1.2 q.2.1 q.2.2).2
  choose s hs' _ using fun p (q : I) => (hβ p q.1.1 q.1.2 (spl q.2.1) q.2.2.1 (g p) (hg p).1 (fix_of (hg p).2 q.2.2)).2
  obtain ⟨p, -, hp1, hp2⟩ := exists_summand_of_eigenvector
    (fun i : I × Fin 3 => hk (KOs i.1.1.1 2) (d.ρ i.1.1.2) (HeckeIndicator₂ i.1.1.1 2 i.2)) (a := fun i => t i.1 i.2) (f := f)
    (fun i => ht i.1 i.2 (Nat.lt_succ_iff.1 i.2.2)) g.support g (fun p i => s p i.1 i.2) (fun p i => hs' p i.1 i.2 (Nat.lt_succ_iff.1 i.2.2)) hs D nd
  refine ⟨p.1.1, p.1.2, p.2.1, p.2.2, fun h => hp2 (det_of_factorsThroughDet p.2.1 p.2.2 h (hg p).1), g p, (hg p).1, e.oc, (hg p).2,
    fun h => hp2 (h ▸ D.zero_mem), fun w i hw hA => ⟨fix_of (hg p).2 hA, t ⟨⟨w, i⟩, hw, hA⟩, fun j hj => ?_, hp ⟨⟨w, i⟩, hw, hA⟩⟩⟩
  rw [hs' p ⟨⟨w, i⟩, hw, hA⟩ j hj]
  exact congrArg (· • g p) (congrFun hp1 (⟨⟨w, i⟩, hw, hA⟩, ⟨j, Nat.lt_succ_iff.2 hj⟩))
end HilbertGaloisRepresentation.A
end
