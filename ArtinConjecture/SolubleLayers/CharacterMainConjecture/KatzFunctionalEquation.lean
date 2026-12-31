import ArtinConjecture.SolubleLayers.CharacterMainConjecture.CriticalTwists.Coefficients
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.KatzMeasures
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.CriticalTwists.Level
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.CriticalTwists.Series
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.HeckeFunctionalEquation

noncomputable section
namespace ArtinSoluble.C.Ord
open Ultra (HasLim hasLim_const_iff)
open Z (WittSubring IsFn IsFnSeq IsSetSeq)
open Mix Wt0 Iwasawa System Filter Topology Lines
open Z (Twist Coords)
open PadicHodge (Qp)

variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {t : Typ B} {K L : LimitField p} {S T U : Set (Place p)} {w : Place p}
  {fr : Frame t K} {z : P.Roots p} {k : GQ → ℤ} {χ : Twist K} {σ : Type} [Fintype σ]
  {W : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Coef p W]
  {star : Bool} {π : ℕ → Z.Form} {θ θ' : Iwasawa W (Cl K.toSubgroup T)} {X : ℕ → GQ → ℂ_[p]}

theorem exists_fin (hT : IsLevel K T) (ψ : Z.FiniteOrderCharacter p (Cl K.toSubgroup T)) :
    ∃ χ, IsPt T χ ∧ IsOfFinOrder χ ∧ (∀ g, up χ g = ψ.u (toCl _ T g)) ∧ ∀ x, ψ.ev (algebraMap W _) x = ev T W χ x := by
  obtain ⟨χ, pt, fin, e⟩ := exists_up (T := T) (ψ := ψ.u.comp (toCl K.toSubgroup T).toMonoidHom) (by
    obtain ⟨U, h⟩ := Z.adicCont_bot.1 ψ.adicCont
    exact ⟨hT, ((Z.isLocallyConstant_of_ker ⟨U, h⟩).comp_continuous (toCl _ T).continuous).isOpen_fiber 1,
      (Cl.exists_pow_mem U).imp fun n a => MonoidHom.ext fun g => (map_pow ψ.u _ _).symm.trans (h _ (a _)), fun w hw g hg => by simp [Z.unrOut_toCl w hw g hg]⟩)
  exact ⟨χ, pt, fin, DFunLike.congr_fun e, AlgHom.congr_fun (pt.eq_ev hT ⟨ψ.ev (algebraMap W _), by simp⟩ (by simp [e]))⟩

theorem eq_of_twists (hT : IsLevel K T) {η : Twist K} (pt : IsPt T η) (h : ∀ χ, IsPt T χ → IsOfFinOrder χ → ev T W (η / χ) θ = ev T W (η / χ) θ') : θ = θ' := by
  refine Z.ext_of_ev (p := p) (P := (· = algebraMap W _)) (by simp) ?_
  rintro _ rfl ψ
  obtain ⟨χ, pχ, fin, -, e⟩ := exists_fin (W := W) hT ψ
  rw [e, e, ← sub_eq_zero, ← map_sub]
  obtain ⟨A, hA⟩ := SpreadingBranches.Chart.exists_of_pt hT pt
  obtain ⟨ξ₀, rfl⟩ := (hA η).1 ⟨pt, fun _ _ => rfl⟩
  obtain ⟨s, -, hs⟩ := Crit.exists_comul W hT (γ := A.q.comp (toCl _ T)) fun w hw g hg => by simp [Z.unrOut_toCl w hw g hg]
  replace hs := fun ξ => hs χ pχ ξ (θ - θ')
  generalize (s (θ - θ')).map (ev T W χ).toRingHom = a at hs
  obtain rfl : a = 0 := PointsOnArcs.eq_zero (hs 1).1 ξ₀ fun ξ f => by
    have := hs (ξ₀ * ξ)
    rw [show χ * (ξ₀ * ξ).comp (A.q.comp (toCl _ T)) = A.pt 1 ξ₀ / (A.pt 1 ξ⁻¹ / χ) from DFunLike.ext _ _ fun g => by
      rw [tdiv, tdiv, A.pt_one, A.pt_one, ← div_mul, mul_div_mul_left_eq_div, mul_comm _ (χ g)]; exact congrArg (χ g * ·) (div_inv_eq_mul (ξ₀ _) (ξ _)).symm,
      map_sub, h _ (pt_div (A.isPt _ _) pχ) (div_eq_mul_inv _ χ ▸ (A.pt_fin 1 f.inv).mul fin.inv), sub_self] at this
    exact this.2
  rw [← mul_one χ]; exact (hs 1).2.unique (by simp)

theorem val_katz {π : Z.Form} (a : π.IsPadicAvatar B.ι 1) {S I μ χ} (h : B.IsKatz star π S I μ) (c : Z.IsChar π.G S χ) (al : IsAlg B π.G χ k)
    (crit : (Typ.katz B star).Crit k) : (Typ.katz B star).val π.G S I χ = μ χ := by
  obtain ⟨π', eq, av, wt⟩ := al
  rw [(h.val _ π' c ⟨eq, ⟨π', eq, av⟩, ?_⟩ fun g => ?_).2, ← eq, Typ.val_eq av]
  · rfl
  · filter_upwards [a.frob, av.frob] with v x y φ fr
    simp [x φ fr, y φ (eq ▸ fr)]
  · have : 1 ≤ k g ↔ g ∈ B.type star := crit g
    simp [wt, ← this] <;> omega

theorem exists_twists (ht : t.Good) (hK : t.Over K) (mu : ∀ g ∈ K, (p : ℤ_[p]) ∣ eps p g - 1) : ∃ η e : Twist K, IsPt (pPlaces p) η ∧ IsPt (pPlaces p) e ∧
    (∀ g, ((η g : Qp p) : ℂ_[p]) = t.eta (toAbsoluteGalois p g)) ∧ ∀ g, (up e g : 𝕌 p) = Z.ofZp p (eps p g) := by
  have iff : ∀ a : ℤ_[p], a.toZMod = 1 ↔ (p : ℤ_[p]) ∣ a - 1 := fun a => by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.sub_mem_ker_iff, map_one]
  let N : OpenSubgroup GQ := ⟨(PadicInt.toZMod.toMonoidHom.comp ((Units.coeHom ℤ_[p]).comp (Cheb.padicCyclotomicCharacter₂ p : GQ →* _))).ker, by
    convert isOpen_lt ((MixedFunctionalEquation.continuous_cyc (p := p)).sub (continuous_const (y := 1))).norm (continuous_const (y := 1))
    refine Set.ext fun g => (iff _).trans ((PadicInt.norm_lt_one_iff_dvd _).symm.trans ?_)
    change _ ↔ ‖cyc p g - 1‖ < 1
    rw [MixedFunctionalEquation.cyc_eq, ← map_one (algebraMap ℚ_[p] ℂ_[p]), ← map_sub, norm_algebraMap']; rfl⟩
  let L : LimitField p := (t.k ⊓ N).comap (toAbsoluteGalois p).toMonoidHom (toAbsoluteGalois p).continuous
  have le : K ≤ L := fun g h => ⟨hK g h, (iff _).2 (mu g h)⟩
  have hL : t.Over L := fun _ h => h.1
  obtain ⟨η, e, a, b, c, -, d, -⟩ := exists_eta (exists_frame ht hL).some ht hL
    (fun g (h : toAbsoluteGalois p g = 1) => show toAbsoluteGalois p g ∈ t.k ⊓ N from h ▸ one_mem _) (fun g h => (iff _).1 h.2) (exists_frame ht.bar hL).some
  exact ⟨η.comp (Z.incl le), e.comp (Z.incl le), ⟨a.unr.incl le, fun _ => a.pro _⟩, ⟨b.unr.incl le, fun _ => b.pro _⟩, fun _ => c _, fun _ => d _⟩

variable (B T π k χ X) in
structure IsLim : Prop where
  pt : IsPt T χ
  lim : IsFnSeq (fun g => emb (χ g : Qp p)) X
  char : ∀ᶠ m in NatHyperfilter, Z.IsChar (π m).G (MixedFunctionalEquation.sq T m) (X m)
  alg : ∀ᶠ m in NatHyperfilter, IsAlg B (π m).G (X m) k

variable (B star π k θ) in
def Interp (I : ℕ → Set QPlace) : Prop :=
  ∀ χ X, IsLim B T k χ π X → HasLim (fun m => (Typ.katz B star).val (π m).G (MixedFunctionalEquation.sq T m) (B.P star ∪ I m) (X m)) (ev T W χ θ)

theorem setSeq_p : IsSetSeq (pPlaces p) fun _ => {v | v.char = p} := fun v =>
  (Place.char_ofSeq (p := p) v).congr_left.trans (Filter.Germ.coe_eq (g := fun _ => p))

end ArtinSoluble.C.Ord
