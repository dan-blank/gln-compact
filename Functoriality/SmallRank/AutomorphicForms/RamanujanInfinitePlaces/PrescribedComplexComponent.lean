import Functoriality.SmallRank.AutomorphicForms.RamanujanInfinitePlaces.ParameterPairs
section
open NumberField IsDedekindDomain Filter Topology Matrix
open scoped Classical
noncomputable section
namespace CyclicBaseChange.ParameterPairCount
open AutomorphicRepresentationsGL hiding WBC ev
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct AutomorphicTensorProduct.Sl ExponentSumReal ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.TemperednessPoleOrders
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U unitaryNormalisation_unitary f_eq)
open BaseChangeAndInduction.Ar (wOf negateWeights₃)
variable {k k₁ : Fld} [NumberField k] [IsCMField k] [NumberField k₁] [IsCMField k₁]
theorem exists_hecke_prescribed_complex_component (hd : HeckeInfinityTypesDense) (w : CP k) (l : ℤ) (s : ℝ) (F : Finset ℝ) : ∃ χ : Hecke k, UH χ ∧
    (∀ y : ℂˣ, (χ.co w y : ℂ) = chC l (s * Complex.I) y) ∧
    ∀ w', w' ≠ w → ∃ t : ℝ, t ∉ F ∧ ∀ y : ℂˣ, (χ.co w' y : ℂ) = chC 0 (t * Complex.I) y := by
  have := empty_case (k := k)
  let lf : CP k → ℤ := Pi.single w l
  let g : (RP k → ℝ) × (CP k → ℝ) → ℝ := fun t => ∏ w' ∈ Finset.univ.erase w, ∏ a ∈ F, (t.2 w' - t.2 w + s - a)
  have gc : Continuous g := by
    refine continuous_finsetProd _ fun w' _ => continuous_finsetProd _ fun a _ => ?_
    fun_prop
  have op : IsOpen {t | g t ≠ 0} := isOpen_ne_fun gc continuous_const
  obtain ⟨x₀, hx⟩ := Infinite.exists_notMem_finset (F.image fun a => a - s)
  have ne : {t | g t ≠ 0}.Nonempty := by
    refine ⟨(0, fun w' => if w' = w then 0 else x₀), Finset.prod_ne_zero_iff.2 fun w' m => Finset.prod_ne_zero_iff.2 fun a ma => ?_⟩
    have nw := (Finset.mem_erase.1 m).1
    simp only [if_neg nw, if_true]
    intro e
    exact hx (Finset.mem_image.2 ⟨a, ma, by linarith⟩)
  obtain ⟨r, gr, χ, u, h⟩ := (hd k 0 lf).inter_open_nonempty _ op ne
  have key : ∀ (w' : CP k) (y : ℂˣ), ((χ.mul (Hecke.abs k ((s - r.2 w : ℝ) * Complex.I))).co w' y : ℂ) =
      chC (lf w') ((r.2 w' + (s - r.2 w) : ℝ) * Complex.I) y := fun w' y => by
    have e1 : (χ.co w' y : ℂ) = chC (lf w') (r.2 w' * Complex.I) y := by
      refine (h _).trans ?_
      rw [Finset.univ_eq_empty, Finset.prod_empty, one_mul, Finset.prod_eq_single w' (fun w'' _ ne => ?_) (by simp)]
      · simp
      · simp [Pi.mulSingle_eq_of_ne ne, chC]
    have e2 : ((Hecke.abs k ((s - r.2 w : ℝ) * Complex.I)).co w' y : ℂ) = chC 0 ((s - r.2 w : ℝ) * Complex.I) y := by
      rw [← hecke_det_complexInclusion]
      refine (abs_det_complexPlace_cpow w' _ (GeneralLinearGroup.scalar (Fin 1) y)).trans ?_
      simp
    refine Eq.trans (b := (χ.co w' y : ℂ) * ((Hecke.abs k ((s - r.2 w : ℝ) * Complex.I)).co w' y : ℂ)) rfl ?_
    rw [e1, e2, Loc.chC_mul _ _ _ _ y.ne_zero, add_zero]
    congr 1; push_cast; ring
  refine ⟨χ.mul (Hecke.abs k ((s - r.2 w : ℝ) * Complex.I)), fun a => ?_, fun y => ?_, fun w' nw => ?_⟩
  · show ‖(χ.χ a : ℂ) * (abI a : ℂ) ^ (((s - r.2 w : ℝ) : ℂ) * Complex.I)‖ = 1
    rw [norm_mul, u a, Complex.norm_cpow_eq_rpow_re_of_pos (AutomorphicRepresentationsGL.ideleNorm_pos₂ a)]
    simp
  · have e : ((r.2 w + (s - r.2 w) : ℝ) : ℂ) = s := by push_cast; ring
    rw [key, e]
    simp [lf]
  · refine ⟨r.2 w' + (s - r.2 w), fun tF => gr ?_, fun y => ?_⟩
    · refine Finset.prod_eq_zero (Finset.mem_erase.2 ⟨nw, Finset.mem_univ _⟩) (Finset.prod_eq_zero tF ?_)
      ring
    · rw [key]
      simp [lf, Pi.single_eq_of_ne nw]
theorem tw_abs {n : ℕ} (f : Cusp k (Fin n)) (χ : Hecke k) (z : ℂ) : (f.twAbs z).tw χ = (f.tw χ).twAbs z := by
  rw [Cusp.twAbs_eq, Cusp.twAbs_eq, PotentialAutomorphyCyclicTowers.tw_tw, PotentialAutomorphyCyclicTowers.tw_tw]
  congr 1
  exact Hecke.ext' fun x => by simp [Hecke.mul, mul_comm]
theorem heckeTwist_eq_normTwist_unitaryPart (σ : CF k) (χ : Hecke k) : cf (σ.f.tw χ) σ.2 = twF (yy σ) (cf ((uu σ).tw χ) σ.2) := by
  have e : σ.f.tw χ = ((uu σ).tw χ).twAbs (yy σ : ℝ) := (congrArg (fun f => f.tw χ) (f_eq σ)).trans (tw_abs _ _ _)
  exact congrArg (fun f => cf f σ.2) e
theorem weakTensor_heckeTwist (I : In) (χ : Hecke k) {π ρ : CF k} {B : Isob k} (W : IsWeakTensorProduct₂ {π} {ρ} B) :
    IsWeakTensorProduct₂ {cf (π.f.tw χ) π.2} {ρ} (twI χ B) := by
  filter_upwards [W, isobaric_satake_twist_eventually_eq I χ B, isobaric_satake_twist_eventually_eq I χ {π}] with v a b c
  have e : ({cf (π.f.tw χ) π.2} : Isob k) = twI χ {π} := by simp [twI]
  rw [e, b, a, c]
  simp only [tens, Multiset.map_bind, Multiset.bind_map, Multiset.map_map, Function.comp]
  exact Multiset.bind_congr fun x _ => Multiset.map_congr rfl fun y _ => by ring
theorem complexParam_heckeTwist (χ : Hecke k) (A : Isob k) (w : CP k) (l : ℤ) (u : ℂ) (h : ∀ y : ℂˣ, (χ.co w y : ℂ) = chC l u y) :
    TotallyRealFunctoriality.coI (twI χ A) w = (TotallyRealFunctoriality.coI A w).map fun a => (a.1 + l, a.2 + u) := by
  simp only [TotallyRealFunctoriality.coI, twI, Multiset.bind_map, Multiset.map_bind]
  exact Multiset.bind_congr fun a _ => complexParameter_twist a.f χ w l u h
theorem ex_over (h : k ≤ k₁) (w : CP k) : ∃ a : CP k₁, wOf (a.1.embedding.comp (incl h)) = w := by
  obtain ⟨φ, hφ⟩ := ex_emb h w.1.embedding
  refine ⟨wOf φ, Subtype.ext ?_⟩
  show InfinitePlace.mk ((wOf φ).1.embedding.comp (incl h)) = w.1
  rcases InfinitePlace.embedding_mk_eq φ with e | e
  · have e' : (wOf φ).1.embedding = φ := e
    rw [e', hφ, InfinitePlace.mk_embedding]
  · have e' : (wOf φ).1.embedding = ComplexEmbedding.conjugate φ := e
    rw [e', BaseChangeAndInduction.Ar.conj_comp, hφ, InfinitePlace.mk_conjugate_eq, InfinitePlace.mk_embedding]
end CyclicBaseChange.ParameterPairCount
end
end
