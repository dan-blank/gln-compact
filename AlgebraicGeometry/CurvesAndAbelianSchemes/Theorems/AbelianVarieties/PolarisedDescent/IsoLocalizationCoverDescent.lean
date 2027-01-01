import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisedAbelianScheme.PullbackMapUnique
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Descent.FaithfullyFlatMorphismDescent
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Descent.FaithfullyFlatAffinePoints
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_locallyIso_of_locallyIso_pullback_pi_localizationAway


universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

theorem solution
    {S : Type u} [CommRing S] {k : ℕ} (r : Fin k → S) (hr : Ideal.span (Set.range r) = ⊤)
    {X X₁ : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of S))
    (f₁ : X₁ ⟶ Spec (CommRingCat.of (∀ i : Fin k, Localization.Away (r i))))
    (c : X₁ ⟶ X) (hc : IsPullback c f₁ f (Spec.map (CommRingCat.ofHom (algebraMap S (∀ i : Fin k, Localization.Away (r i))))))
    (L M : X.Modules)
    (h : ∀ s₁ : ↥(Spec (CommRingCat.of (∀ i : Fin k, Localization.Away (r i)))),
      ∃ U₁ : (Spec (CommRingCat.of (∀ i : Fin k, Localization.Away (r i)))).Opens, s₁ ∈ U₁ ∧
        Nonempty ((Scheme.Modules.pullback (f₁ ⁻¹ᵁ U₁).ι).obj ((Scheme.Modules.pullback c).obj L) ≅
          (Scheme.Modules.pullback (f₁ ⁻¹ᵁ U₁).ι).obj ((Scheme.Modules.pullback c).obj M))) :
    ∀ s : ↥(Spec (CommRingCat.of S)), ∃ U : (Spec (CommRingCat.of S)).Opens, s ∈ U ∧
      Nonempty ((Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj L ≅ (Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj M) := by
  classical
  intro s

  obtain ⟨i, hi⟩ : ∃ i, r i ∉ s.asIdeal := by
    by_contra hall
    push Not at hall
    have hle : Ideal.span (Set.range r) ≤ s.asIdeal := Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hall i)
    rw [hr, top_le_iff] at hle
    exact s.isPrime.ne_top hle

  let Sᵢ := Localization.Away (r i)
  let ℓ := Spec.map (CommRingCat.ofHom (algebraMap S Sᵢ))
  let j := Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun i : Fin k => Localization.Away (r i)) i))
  let π := Spec.map (CommRingCat.ofHom (algebraMap S (∀ i : Fin k, Localization.Away (r i))))
  have hjπ : j ≫ π = ℓ := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun φ => Spec.map (CommRingCat.ofHom φ)) (RingHom.ext fun x => rfl)
  have : IsOpenImmersion ℓ := inferInstance

  obtain ⟨s', hs'⟩ : s ∈ Set.range ℓ.base := by
    change s ∈ Set.range (PrimeSpectrum.comap (algebraMap S Sᵢ))
    rw [PrimeSpectrum.localization_away_comap_range Sᵢ (r i)]
    exact hi
  obtain ⟨U₁, hs₁, ⟨Φ⟩⟩ := h (j.base s')

  let W : (Spec (CommRingCat.of Sᵢ)).Opens := j ⁻¹ᵁ U₁
  let U : (Spec (CommRingCat.of S)).Opens := ℓ ''ᵁ W
  have hsU : s ∈ U := ⟨s', hs₁, hs'⟩
  refine ⟨U, hsU, ?_⟩

  have hrange : Set.range ((f ⁻¹ᵁ U).ι ≫ f).base ⊆ Set.range ℓ.base := by
    rintro _ ⟨x, rfl⟩
    have hx : f.base x.1 ∈ U := x.2
    obtain ⟨y, -, hy⟩ := hx
    refine ⟨y, ?_⟩
    show ℓ.base y = f.base ((f ⁻¹ᵁ U).ι.base x)
    exact hy

  let m := IsOpenImmersion.lift ℓ ((f ⁻¹ᵁ U).ι ≫ f) hrange
  have hm : m ≫ ℓ = (f ⁻¹ᵁ U).ι ≫ f := IsOpenImmersion.lift_fac _ _ _

  have w : (f ⁻¹ᵁ U).ι ≫ f = (m ≫ j) ≫ π := by rw [Category.assoc, hjπ, hm]
  let ρ₀ := hc.lift (f ⁻¹ᵁ U).ι (m ≫ j) w
  have hρ₀c : ρ₀ ≫ c = (f ⁻¹ᵁ U).ι := hc.lift_fst _ _ _
  have hρ₀f : ρ₀ ≫ f₁ = m ≫ j := hc.lift_snd _ _ _

  have hmem : ∀ x, ρ₀.base x ∈ f₁ ⁻¹ᵁ U₁ := by
    intro x
    show f₁.base (ρ₀.base x) ∈ U₁
    have e1 : (ρ₀ ≫ f₁).base x = (m ≫ j).base x := by rw [hρ₀f]
    change f₁.base (ρ₀.base x) = j.base (m.base x) at e1
    rw [e1]
    have h1 : ℓ.base (m.base x) ∈ ℓ ''ᵁ W := by
      have e2 : (m ≫ ℓ).base x = ((f ⁻¹ᵁ U).ι ≫ f).base x := by rw [hm]
      change ℓ.base (m.base x) = f.base ((f ⁻¹ᵁ U).ι.base x) at e2
      rw [e2]
      exact x.2
    have h2 : m.base x ∈ ℓ ⁻¹ᵁ (ℓ ''ᵁ W) := h1
    rw [Scheme.Hom.preimage_image_eq] at h2
    exact h2
  have hrange₁ : Set.range ρ₀.base ⊆ Set.range (f₁ ⁻¹ᵁ U₁).ι.base := by
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨ρ₀.base x, hmem x⟩, rfl⟩
  let ρ := IsOpenImmersion.lift (f₁ ⁻¹ᵁ U₁).ι ρ₀ hrange₁
  have hρ : ρ ≫ (f₁ ⁻¹ᵁ U₁).ι = ρ₀ := IsOpenImmersion.lift_fac _ _ _
  have key : (f ⁻¹ᵁ U).ι = ρ ≫ (f₁ ⁻¹ᵁ U₁).ι ≫ c := by rw [← Category.assoc, hρ, hρ₀c]

  exact ⟨(Scheme.Modules.pullbackCongr key).app L ≪≫
    ((Scheme.Modules.pullbackComp ρ ((f₁ ⁻¹ᵁ U₁).ι ≫ c)).app L).symm ≪≫
    (Scheme.Modules.pullback ρ).mapIso (((Scheme.Modules.pullbackComp (f₁ ⁻¹ᵁ U₁).ι c).app L).symm ≪≫ Φ ≪≫
      (Scheme.Modules.pullbackComp (f₁ ⁻¹ᵁ U₁).ι c).app M) ≪≫
    (Scheme.Modules.pullbackComp ρ ((f₁ ⁻¹ᵁ U₁).ι ≫ c)).app M ≪≫
    (Scheme.Modules.pullbackCongr key.symm).app M⟩
end
end S_AlgebraicGeometry_Scheme_Modules_locallyIso_of_locallyIso_pullback_pi_localizationAway
end FermatProofs
section


universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.Modules.locallyIso_of_locallyIso_pullback_pi_localizationAway
    {S : Type u} [CommRing S] {k : ℕ} (r : Fin k → S) (hr : Ideal.span (Set.range r) = ⊤)
    {X X₁ : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of S))
    (f₁ : X₁ ⟶ Spec (CommRingCat.of (∀ i : Fin k, Localization.Away (r i))))
    (c : X₁ ⟶ X) (hc : IsPullback c f₁ f (Spec.map (CommRingCat.ofHom (algebraMap S (∀ i : Fin k, Localization.Away (r i))))))
    (L M : X.Modules)
    (h : ∀ s₁ : ↥(Spec (CommRingCat.of (∀ i : Fin k, Localization.Away (r i)))),
      ∃ U₁ : (Spec (CommRingCat.of (∀ i : Fin k, Localization.Away (r i)))).Opens, s₁ ∈ U₁ ∧
        Nonempty ((Scheme.Modules.pullback (f₁ ⁻¹ᵁ U₁).ι).obj ((Scheme.Modules.pullback c).obj L) ≅
          (Scheme.Modules.pullback (f₁ ⁻¹ᵁ U₁).ι).obj ((Scheme.Modules.pullback c).obj M))) :
    ∀ s : ↥(Spec (CommRingCat.of S)), ∃ U : (Spec (CommRingCat.of S)).Opens, s ∈ U ∧
      Nonempty ((Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj L ≅ (Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj M) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_locallyIso_of_locallyIso_pullback_pi_localizationAway.solution
end
namespace FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_iso_of_iso_of_isPullback_pi_localizationAway_of_three_le


p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra~schemeHomOverComp~schemeHomOverComp_coe GoodReductionJacobian"
open scoped TensorProduct

universe u

noncomputable section

namespace RigidifiedPolarisedComparison

section MulTransport

variable {R : Type} [CommRing R] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of R)}

theorem mul_val_congr (L : RelativeGroupLaw R f) {T : Scheme.{0}} {t₁ t₂ : T ⟶ Spec (CommRingCat.of R)} (h : t₁ = t₂)
    (x y : SchemeHomOver t₁ f) (x' y' : SchemeHomOver t₂ f) (hx : x.1 = x'.1) (hy : y.1 = y'.1) :
    (L.mul t₁ x y).1 = (L.mul t₂ x' y').1 := by
  subst h
  obtain rfl : x = x' := Subtype.ext hx
  obtain rfl : y = y' := Subtype.ext hy
  rfl

end MulTransport

section Cmp

variable {g d n : ℕ}

structure Cmp {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S')
    (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S') (gA : u'.A ⟶ u.A) : Prop where
  sq : CategoryTheory.IsPullback gA u'.f u.f (Spec.map (CommRingCat.ofHom φ))
  mul : ∀ {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of S')) (x y : SchemeHomOver t' u'.f),
      (u'.L.mul t' x y).1 ≫ gA =
        (u.L.mul (t' ≫ Spec.map (CommRingCat.ofHom φ))
          ⟨x.1 ≫ gA, by rw [Category.assoc, sq.w, ← Category.assoc, x.2]⟩
          ⟨y.1 ≫ gA, by rw [Category.assoc, sq.w, ← Category.assoc, y.2]⟩).1
  lev : ∀ i, (u'.P i).1 ≫ gA = Spec.map (CommRingCat.ofHom φ) ≫ (u.P i).1

theorem Cmp.of_isPullback {S S' : Type} [CommRing S] [CommRing S'] {φ : S →+* S'}
    {u : PolarisedAbelianScheme g d n S} {u' : PolarisedAbelianScheme g d n S'}
    (h : PolarisedAbelianScheme.IsPullback φ u u') :
    ∃ gA : u'.A ⟶ u.A, Cmp φ u u' gA ∧ Nonempty ((Scheme.Modules.pullback gA).obj u.pol ≅ u'.pol) := by
  obtain ⟨gA, hg, hmul, hP, polarization_condition⟩ := h
  exact ⟨gA, ⟨hg, hmul, hP⟩, polarization_condition⟩

theorem specMap_comp {S S' S'' : Type} [CommRing S] [CommRing S'] [CommRing S''] (φ : S →+* S') (ψ : S' →+* S'') :
    Spec.map (CommRingCat.ofHom (ψ.comp φ)) = Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map (CommRingCat.ofHom φ) := by
  rw [CommRingCat.ofHom_comp, Spec.map_comp]

theorem Cmp.congr {S S' : Type} [CommRing S] [CommRing S'] {φ φ' : S →+* S'}
    {u : PolarisedAbelianScheme g d n S} {u' : PolarisedAbelianScheme g d n S'} {gA : u'.A ⟶ u.A}
    (h : Cmp φ u u' gA) (e : φ = φ') : Cmp φ' u u' gA := by
  subst e; exact h

theorem Cmp.comp {S S' S'' : Type} [CommRing S] [CommRing S'] [CommRing S''] {φ : S →+* S'} {ψ : S' →+* S''}
    {u : PolarisedAbelianScheme g d n S} {u' : PolarisedAbelianScheme g d n S'} {u'' : PolarisedAbelianScheme g d n S''}
    {a : u'.A ⟶ u.A} {b : u''.A ⟶ u'.A} (ha : Cmp φ u u' a) (hb : Cmp ψ u' u'' b) :
    Cmp (ψ.comp φ) u u'' (b ≫ a) := by
  have hsq : CategoryTheory.IsPullback (b ≫ a) u''.f u.f (Spec.map (CommRingCat.ofHom (ψ.comp φ))) := by
    rw [specMap_comp]; exact hb.sq.paste_horiz ha.sq
  refine ⟨hsq, ?_, ?_⟩
  · intro T t x y
    rw [← Category.assoc, hb.mul, ha.mul]
    exact mul_val_congr u.L (by rw [specMap_comp, Category.assoc]) _ _ _ _ (Category.assoc _ _ _) (Category.assoc _ _ _)
  · intro i
    rw [← Category.assoc, hb.lev, Category.assoc, ha.lev, ← Category.assoc, specMap_comp]

theorem Cmp.of_iso {S S' : Type} [CommRing S] [CommRing S'] {φ : S →+* S'}
    {u : PolarisedAbelianScheme g d n S} {u' w : PolarisedAbelianScheme g d n S'}
    {a : u'.A ⟶ u.A} (ha : Cmp φ u u' a) (e : w.A ≅ u'.A) (he : e.hom ≫ u'.f = w.f)
    (hemul : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of S')) (x y : SchemeHomOver t w.f),
      (w.L.mul t x y).1 ≫ e.hom =
        (u'.L.mul t ⟨x.1 ≫ e.hom, by rw [Category.assoc, he]; exact x.2⟩
          ⟨y.1 ≫ e.hom, by rw [Category.assoc, he]; exact y.2⟩).1)
    (heP : ∀ i, (w.P i).1 ≫ e.hom = (u'.P i).1) :
    Cmp φ u w (e.hom ≫ a) := by
  have h1 : CategoryTheory.IsPullback e.hom w.f u'.f (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by rw [he, Category.comp_id]⟩
  have hsq : CategoryTheory.IsPullback (e.hom ≫ a) w.f u.f (Spec.map (CommRingCat.ofHom φ)) := by
    have := h1.paste_horiz ha.sq
    rwa [Category.id_comp] at this
  refine ⟨hsq, ?_, ?_⟩
  · intro T t x y
    rw [← Category.assoc, hemul, ha.mul]
    exact mul_val_congr u.L rfl _ _ _ _ (Category.assoc _ _ _) (Category.assoc _ _ _)
  · intro i
    rw [← Category.assoc, heP, ha.lev]

theorem Cmp.lift {S S' S'' : Type} [CommRing S] [CommRing S'] [CommRing S''] {φ : S →+* S'} {ψ : S' →+* S''} {χ : S →+* S''}
    (hχ : χ = ψ.comp φ)
    {u : PolarisedAbelianScheme g d n S} {u' : PolarisedAbelianScheme g d n S'} {w : PolarisedAbelianScheme g d n S''}
    {a : u'.A ⟶ u.A} (ha : Cmp φ u u' a) {m : w.A ⟶ u.A} (hm : Cmp χ u w m) :
    ∃ b : w.A ⟶ u'.A, b ≫ a = m ∧ Cmp ψ u' w b := by
  subst hχ
  have hw : m ≫ u.f = (w.f ≫ Spec.map (CommRingCat.ofHom ψ)) ≫ Spec.map (CommRingCat.ofHom φ) := by
    rw [hm.sq.w, specMap_comp, Category.assoc]
  let b : w.A ⟶ u'.A := ha.sq.lift m (w.f ≫ Spec.map (CommRingCat.ofHom ψ)) hw
  have hb₁ : b ≫ a = m := ha.sq.lift_fst _ _ _
  have hb₂ : b ≫ u'.f = w.f ≫ Spec.map (CommRingCat.ofHom ψ) := ha.sq.lift_snd _ _ _
  have hsq : CategoryTheory.IsPullback b w.f u'.f (Spec.map (CommRingCat.ofHom ψ)) := by
    refine IsPullback.of_right ?_ hb₂ ha.sq
    rw [hb₁, ← specMap_comp]
    exact hm.sq
  refine ⟨b, hb₁, hsq, ?_, ?_⟩
  · intro T t x y
    apply ha.sq.hom_ext
    · rw [Category.assoc, hb₁, hm.mul, ha.mul]
      exact mul_val_congr u.L (by rw [specMap_comp, Category.assoc]) _ _ _ _
        (show x.1 ≫ m = (x.1 ≫ b) ≫ a by rw [Category.assoc, hb₁])
        (show y.1 ≫ m = (y.1 ≫ b) ≫ a by rw [Category.assoc, hb₁])
    · simp only [Category.assoc, hb₂, reassoc_of% (w.L.mul t x y).2]
      exact ((u'.L.mul _ _ _).2).symm
  · intro i
    apply ha.sq.hom_ext
    · rw [Category.assoc, hb₁, hm.lev, Category.assoc, ha.lev, ← Category.assoc, specMap_comp]
    · rw [Category.assoc, hb₂, ← Category.assoc, (w.P i).2, Category.assoc, (u'.P i).2, Category.id_comp,
        Category.comp_id]

end Cmp

section LocIso

def LocIso {R : Type} [CommRing R] {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R)) (M N : X.Modules) : Prop :=
  ∀ s : ↥(Spec (CommRingCat.of R)), ∃ U : (Spec (CommRingCat.of R)).Opens, s ∈ U ∧
    Nonempty ((Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj M ≅ (Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj N)

variable {R : Type} [CommRing R] {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of R)}

theorem LocIso.of_iso {M N : X.Modules} (e : M ≅ N) : LocIso f M N :=
  fun s => ⟨⊤, TopologicalSpace.Opens.mem_top s, ⟨(Scheme.Modules.pullback _).mapIso e⟩⟩

theorem LocIso.rfl (M : X.Modules) : LocIso f M M := LocIso.of_iso (Iso.refl M)

theorem LocIso.symm {M N : X.Modules} (h : LocIso f M N) : LocIso f N M := fun s => by
  obtain ⟨U, hs, ⟨e⟩⟩ := h s
  exact ⟨U, hs, ⟨e.symm⟩⟩

def restrictIso {M N : X.Modules} {U V : (Spec (CommRingCat.of R)).Opens} (hVU : V ≤ U)
    (e : (Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj M ≅ (Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj N) :
    (Scheme.Modules.pullback (f ⁻¹ᵁ V).ι).obj M ≅ (Scheme.Modules.pullback (f ⁻¹ᵁ V).ι).obj N :=
  have hle : f ⁻¹ᵁ V ≤ f ⁻¹ᵁ U := f.preimage_mono hVU
  have hι : (f ⁻¹ᵁ V).ι = X.homOfLE hle ≫ (f ⁻¹ᵁ U).ι := (X.homOfLE_ι hle).symm
  (Scheme.Modules.pullbackCongr hι).app M ≪≫ ((Scheme.Modules.pullbackComp (X.homOfLE hle) (f ⁻¹ᵁ U).ι).app M).symm ≪≫
    (Scheme.Modules.pullback (X.homOfLE hle)).mapIso e ≪≫
    (Scheme.Modules.pullbackComp (X.homOfLE hle) (f ⁻¹ᵁ U).ι).app N ≪≫ (Scheme.Modules.pullbackCongr hι.symm).app N

theorem LocIso.trans {M N P : X.Modules} (h₁ : LocIso f M N) (h₂ : LocIso f N P) : LocIso f M P := fun s => by
  obtain ⟨U, hsU, ⟨e₁⟩⟩ := h₁ s
  obtain ⟨V, hsV, ⟨e₂⟩⟩ := h₂ s
  exact ⟨U ⊓ V, ⟨hsU, hsV⟩, ⟨restrictIso inf_le_left e₁ ≪≫ restrictIso inf_le_right e₂⟩⟩

theorem LocIso.pullback {R' : Type} [CommRing R'] {Y : Scheme.{0}} {f' : Y ⟶ Spec (CommRingCat.of R')}
    (ψ : R →+* R') (k : Y ⟶ X) (hk : k ≫ f = f' ≫ Spec.map (CommRingCat.ofHom ψ))
    {M N : X.Modules} (h : LocIso f M N) :
    LocIso f' ((Scheme.Modules.pullback k).obj M) ((Scheme.Modules.pullback k).obj N) := fun s' => by
  obtain ⟨U, hsU, ⟨e⟩⟩ := h ((Spec.map (CommRingCat.ofHom ψ)).base s')
  refine ⟨Spec.map (CommRingCat.ofHom ψ) ⁻¹ᵁ U, hsU, ?_⟩
  have hle : f' ⁻¹ᵁ (Spec.map (CommRingCat.ofHom ψ) ⁻¹ᵁ U) ≤ k ⁻¹ᵁ (f ⁻¹ᵁ U) := by
    rw [← Scheme.Hom.comp_preimage, ← hk, Scheme.Hom.comp_preimage]
  let r := k.resLE (f ⁻¹ᵁ U) (f' ⁻¹ᵁ (Spec.map (CommRingCat.ofHom ψ) ⁻¹ᵁ U)) hle
  have hr : (f' ⁻¹ᵁ (Spec.map (CommRingCat.ofHom ψ) ⁻¹ᵁ U)).ι ≫ k = r ≫ (f ⁻¹ᵁ U).ι :=
    (Scheme.Hom.resLE_comp_ι k hle).symm
  exact ⟨(Scheme.Modules.pullbackComp _ k).app M ≪≫ (Scheme.Modules.pullbackCongr hr).app M ≪≫
    ((Scheme.Modules.pullbackComp r _).app M).symm ≪≫ (Scheme.Modules.pullback r).mapIso e ≪≫
    (Scheme.Modules.pullbackComp r _).app N ≪≫ (Scheme.Modules.pullbackCongr hr.symm).app N ≪≫
    ((Scheme.Modules.pullbackComp _ k).app N).symm⟩

end LocIso

def pullbackCompIso {X Y Z : Scheme.{0}} (k : X ⟶ Y) (l : Y ⟶ Z) (M : Z.Modules) :
    (Scheme.Modules.pullback (k ≫ l)).obj M ≅ (Scheme.Modules.pullback k).obj ((Scheme.Modules.pullback l).obj M) :=
  ((Scheme.Modules.pullbackComp k l).app M).symm

end RigidifiedPolarisedComparison

end

noncomputable section

namespace RigidifiedPolarisedComparison

section Descent

variable {g d n : ℕ} {S S' : Type} [CommRing S] [CommRing S'] [Algebra S S'] [Module.FaithfullyFlat S S']

theorem includeLeftRingHom_comp_algebraMap :
    (Algebra.TensorProduct.includeLeftRingHom : S' →+* S' ⊗[S] S').comp (algebraMap S S') =
      (Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S').toRingHom.comp (algebraMap S S') := by
  ext r
  have h1 := (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] S').commutes r
  have h2 := (Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S').commutes r
  first
    | exact h1.trans h2.symm
    | simp [Algebra.TensorProduct.includeLeftRingHom_apply, Algebra.TensorProduct.includeRight_apply,
        Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul,
        Algebra.TensorProduct.one_def]

theorem specMap_epi {Y : Scheme.{0}} (a b : Spec (CommRingCat.of S) ⟶ Y)
    (h : Spec.map (CommRingCat.ofHom (algebraMap S S')) ≫ a = Spec.map (CommRingCat.ofHom (algebraMap S S')) ≫ b) : a = b := by
  have hc : Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : S' →+* S' ⊗[S] S')) ≫
        (Spec.map (CommRingCat.ofHom (algebraMap S S')) ≫ a) =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S').toRingHom) ≫
        (Spec.map (CommRingCat.ofHom (algebraMap S S')) ≫ a) := by
    rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← CommRingCat.ofHom_comp, includeLeftRingHom_comp_algebraMap]
  obtain ⟨φ, -, huniq⟩ := AlgebraicGeometry.existsUnique_specMap_comp_eq_of_faithfullyFlat
    (Spec.map (CommRingCat.ofHom (algebraMap S S')) ≫ a) hc
  exact (huniq a rfl).trans (huniq b h.symm).symm

theorem descend (hn : 3 ≤ n) (hn' : IsUnit ((n : ℕ) : S))
    (u u' : PolarisedAbelianScheme g d n S) (v : PolarisedAbelianScheme g d n S') (c : v.A ⟶ u.A)
    (hc : Cmp (algebraMap S S') u v c) (κ : (Scheme.Modules.pullback c).obj u.pol ≅ v.pol)
    (ψ : v.A ⟶ u'.A) (hψ : Cmp (algebraMap S S') u' v ψ)
    (hψpol : LocIso v.f ((Scheme.Modules.pullback ψ).obj u'.pol) v.pol) :
    (∃ E : u.A ⟶ u'.A, c ≫ E = ψ) ∧ (∀ {Y : Scheme.{0}} (a b : u.A ⟶ Y), c ≫ a = c ≫ b → a = b) := by
  classical
  set alg := algebraMap S S' with halg
  set i₁ := (Algebra.TensorProduct.includeLeftRingHom : S' →+* S' ⊗[S] S') with hi₁
  set i₂ := (Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S').toRingHom with hi₂
  have E12 : i₁.comp alg = i₂.comp alg := by rw [hi₁, hi₂, halg]; exact includeLeftRingHom_comp_algebraMap
  have hn'' : IsUnit ((n : ℕ) : S' ⊗[S] S') := by
    simpa only [map_natCast] using hn'.map (algebraMap S (S' ⊗[S] S'))

  obtain ⟨w, hw⟩ := PolarisedAbelianScheme.exists_isPullback i₁ v
  obtain ⟨p, hp, ⟨κp⟩⟩ := Cmp.of_isPullback hw
  obtain ⟨q, hqc, hq⟩ := Cmp.lift (ψ := i₂) (χ := i₂.comp alg) rfl hc ((hc.comp hp).congr E12)

  have huniq : ∀ {Y : Scheme.{0}} (a b : u.A ⟶ Y), c ≫ a = c ≫ b → a = b := by
    intro Y a b hab
    have hcoc : p ≫ (c ≫ a) = q ≫ (c ≫ a) := by rw [← Category.assoc, ← Category.assoc, hqc]
    obtain ⟨φ, -, hu⟩ := AlgebraicGeometry.existsUnique_comp_eq_of_isPullback_of_faithfullyFlat u.f v.f c hc.sq w.f p q
      hp.sq hq.sq hqc.symm (c ≫ a) hcoc
    exact (hu a rfl).trans (hu b hab.symm).symm
  refine ⟨?_, huniq⟩

  have hg₁ : Cmp (i₁.comp alg) u' w (p ≫ ψ) := hψ.comp hp
  have hg₂ : Cmp (i₁.comp alg) u' w (q ≫ ψ) := (hψ.comp hq).congr E12.symm
  have hpol₁ : LocIso w.f ((Scheme.Modules.pullback (p ≫ ψ)).obj u'.pol) w.pol :=
    (LocIso.of_iso (pullbackCompIso p ψ u'.pol)).trans
      ((LocIso.pullback _ p hp.sq.w hψpol).trans (LocIso.of_iso κp))
  have G : (Scheme.Modules.pullback q).obj v.pol ≅ w.pol :=
    (Scheme.Modules.pullback q).mapIso κ.symm ≪≫ (pullbackCompIso q c u.pol).symm ≪≫
      (Scheme.Modules.pullbackCongr hqc).app u.pol ≪≫ pullbackCompIso p c u.pol ≪≫
      (Scheme.Modules.pullback p).mapIso κ ≪≫ κp
  have hpol₂ : LocIso w.f ((Scheme.Modules.pullback (q ≫ ψ)).obj u'.pol) w.pol :=
    (LocIso.of_iso (pullbackCompIso q ψ u'.pol)).trans
      ((LocIso.pullback _ q hq.sq.w hψpol).trans (LocIso.of_iso G))
  have hcyc : p ≫ ψ = q ≫ ψ :=
    AlgebraicGeometry.PolarisedAbelianScheme.eq_of_isPullback_of_isPullback_of_three_le_of_locally hn (i₁.comp alg) hn''
      u' w _ _ hg₁.sq hg₁.mul hg₁.lev hpol₁ hg₂.sq hg₂.mul hg₂.lev hpol₂
  obtain ⟨E, hE, -⟩ := AlgebraicGeometry.existsUnique_comp_eq_of_isPullback_of_faithfullyFlat u.f v.f c hc.sq w.f p q
    hp.sq hq.sq hqc.symm ψ hcyc
  exact ⟨E, hE⟩

theorem baseChange_epi {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of S)) {Y : Scheme.{0}} (a b : T ⟶ Y)
    (h : pullback.fst t (Spec.map (CommRingCat.ofHom (algebraMap S S'))) ≫ a =
      pullback.fst t (Spec.map (CommRingCat.ofHom (algebraMap S S'))) ≫ b) : a = b := by
  classical
  set alg := algebraMap S S' with halg
  set i₁ := (Algebra.TensorProduct.includeLeftRingHom : S' →+* S' ⊗[S] S') with hi₁
  set i₂ := (Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S').toRingHom with hi₂
  have E12 : i₁.comp alg = i₂.comp alg := by rw [hi₁, hi₂, halg]; exact includeLeftRingHom_comp_algebraMap
  have hS : Spec.map (CommRingCat.ofHom i₁) ≫ Spec.map (CommRingCat.ofHom alg) =
      Spec.map (CommRingCat.ofHom i₂) ≫ Spec.map (CommRingCat.ofHom alg) := by
    rw [← specMap_comp, ← specMap_comp, E12]
  let p := pullback.fst t (Spec.map (CommRingCat.ofHom alg))
  let t' := pullback.snd t (Spec.map (CommRingCat.ofHom alg))
  have hp : IsPullback p t' t (Spec.map (CommRingCat.ofHom alg)) := IsPullback.of_hasPullback _ _
  let q₁ := pullback.fst t' (Spec.map (CommRingCat.ofHom i₁))
  let t'' := pullback.snd t' (Spec.map (CommRingCat.ofHom i₁))
  have hq₁ : IsPullback q₁ t'' t' (Spec.map (CommRingCat.ofHom i₁)) := IsPullback.of_hasPullback _ _
  have w : (q₁ ≫ p) ≫ t = (t'' ≫ Spec.map (CommRingCat.ofHom i₂)) ≫ Spec.map (CommRingCat.ofHom alg) := by
    rw [Category.assoc, hp.w, ← Category.assoc, hq₁.w, Category.assoc, Category.assoc, hS]
  let q₂ := hp.lift (q₁ ≫ p) (t'' ≫ Spec.map (CommRingCat.ofHom i₂)) w
  have hq₂₁ : q₂ ≫ p = q₁ ≫ p := hp.lift_fst _ _ _
  have hq₂₂ : q₂ ≫ t' = t'' ≫ Spec.map (CommRingCat.ofHom i₂) := hp.lift_snd _ _ _
  have hq₂ : IsPullback q₂ t'' t' (Spec.map (CommRingCat.ofHom i₂)) := by
    refine IsPullback.of_right ?_ hq₂₂ hp
    rw [hq₂₁, ← hS]
    exact hq₁.paste_horiz hp
  have hcoc : q₁ ≫ (p ≫ a) = q₂ ≫ (p ≫ a) := by rw [← Category.assoc, ← Category.assoc, hq₂₁]
  obtain ⟨φ, -, hu⟩ := AlgebraicGeometry.existsUnique_comp_eq_of_isPullback_of_faithfullyFlat t t' p hp t'' q₁ q₂
    hq₁ hq₂ hq₂₁.symm (p ≫ a) hcoc
  exact (hu a rfl).trans (hu b h.symm).symm

end Descent

end RigidifiedPolarisedComparison

open RigidifiedPolarisedComparison in
theorem solution
    {g d n : ℕ} (hn : 3 ≤ n) {S : Type} [CommRing S] (hn' : IsUnit ((n : ℕ) : S))
    {k : ℕ} (r : Fin k → S) (hr : Ideal.span (Set.range r) = ⊤)
    [Module.FaithfullyFlat S (∀ i : Fin k, Localization.Away (r i))]
    (u₁ u₂ : PolarisedAbelianScheme g d n S) (w₁ w₂ : PolarisedAbelianScheme g d n (∀ i : Fin k, Localization.Away (r i)))
    (h₁ : PolarisedAbelianScheme.IsPullback (algebraMap S (∀ i : Fin k, Localization.Away (r i))) u₁ w₁)
    (h₂ : PolarisedAbelianScheme.IsPullback (algebraMap S (∀ i : Fin k, Localization.Away (r i))) u₂ w₂)
    (h : PolarisedAbelianScheme.Iso w₁ w₂) :
    PolarisedAbelianScheme.Iso u₁ u₂ := by
  classical
  obtain ⟨c₁, hc₁, ⟨κ₁⟩⟩ := Cmp.of_isPullback h₁
  obtain ⟨c₂, hc₂, ⟨κ₂⟩⟩ := Cmp.of_isPullback h₂
  obtain ⟨e, he, hemul, heP, hepol⟩ := h

  have he' : e.inv ≫ w₁.f = w₂.f := by rw [← he, Iso.inv_hom_id_assoc]
  have hemul' : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of (∀ i : Fin k, Localization.Away (r i)))) (x y : SchemeHomOver t w₂.f),
      (w₂.L.mul t x y).1 ≫ e.inv =
        (w₁.L.mul t ⟨x.1 ≫ e.inv, by rw [Category.assoc, he']; exact x.2⟩
          ⟨y.1 ≫ e.inv, by rw [Category.assoc, he']; exact y.2⟩).1 := by
    intro T t x y
    have h0 := hemul t ⟨x.1 ≫ e.inv, by rw [Category.assoc, he']; exact x.2⟩
      ⟨y.1 ≫ e.inv, by rw [Category.assoc, he']; exact y.2⟩
    have h2 := congrArg (· ≫ e.inv) h0
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h2
    rw [h2]
    congr 1
    exact mul_val_congr w₂.L rfl _ _ _ _
      (show x.1 = (x.1 ≫ e.inv) ≫ e.hom by rw [Category.assoc, Iso.inv_hom_id, Category.comp_id])
      (show y.1 = (y.1 ≫ e.inv) ≫ e.hom by rw [Category.assoc, Iso.inv_hom_id, Category.comp_id])
  have heP' : ∀ i, (w₂.P i).1 ≫ e.inv = (w₁.P i).1 := fun i => by
    rw [← heP i, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hepol' : LocIso w₂.f ((Scheme.Modules.pullback e.inv).obj w₁.pol) w₂.pol := by
    have hk : e.inv ≫ w₁.f = w₂.f ≫ Spec.map (CommRingCat.ofHom (RingHom.id (∀ i : Fin k, Localization.Away (r i)))) := by
      rw [he', CommRingCat.ofHom_id, Spec.map_id, Category.comp_id]
    have L0 := LocIso.pullback _ e.inv hk hepol
    exact L0.symm.trans (LocIso.of_iso ((pullbackCompIso e.inv e.hom w₂.pol).symm ≪≫
      (Scheme.Modules.pullbackCongr e.inv_hom_id).app w₂.pol ≪≫ (Scheme.Modules.pullbackId _).app w₂.pol))

  have hψ₁ : Cmp (algebraMap S (∀ i : Fin k, Localization.Away (r i))) u₂ w₁ (e.hom ≫ c₂) := hc₂.of_iso e he hemul heP
  have hψ₂ : Cmp (algebraMap S (∀ i : Fin k, Localization.Away (r i))) u₁ w₂ (e.inv ≫ c₁) := hc₁.of_iso e.symm he' hemul' heP'
  have hψpol₁ : LocIso w₁.f ((Scheme.Modules.pullback (e.hom ≫ c₂)).obj u₂.pol) w₁.pol :=
    (LocIso.of_iso (pullbackCompIso e.hom c₂ u₂.pol ≪≫ (Scheme.Modules.pullback e.hom).mapIso κ₂)).trans hepol
  have hψpol₂ : LocIso w₂.f ((Scheme.Modules.pullback (e.inv ≫ c₁)).obj u₁.pol) w₂.pol :=
    (LocIso.of_iso (pullbackCompIso e.inv c₁ u₁.pol ≪≫ (Scheme.Modules.pullback e.inv).mapIso κ₁)).trans hepol'
  obtain ⟨⟨E₁, hE₁⟩, uniq₁⟩ := descend hn hn' u₁ u₂ w₁ c₁ hc₁ κ₁ (e.hom ≫ c₂) hψ₁ hψpol₁
  obtain ⟨⟨E₂, hE₂⟩, uniq₂⟩ := descend hn hn' u₂ u₁ w₂ c₂ hc₂ κ₂ (e.inv ≫ c₁) hψ₂ hψpol₂
  have h12 : E₁ ≫ E₂ = 𝟙 _ := uniq₁ _ _ (by
    rw [← Category.assoc, hE₁, Category.assoc, hE₂, ← Category.assoc, Iso.hom_inv_id, Category.id_comp, Category.comp_id])
  have h21 : E₂ ≫ E₁ = 𝟙 _ := uniq₂ _ _ (by
    rw [← Category.assoc, hE₂, Category.assoc, hE₁, ← Category.assoc, Iso.inv_hom_id, Category.id_comp, Category.comp_id])
  let E : u₁.A ≅ u₂.A := ⟨E₁, E₂, h12, h21⟩
  have hEf : E.hom ≫ u₂.f = u₁.f := uniq₁ _ _ (by
    show c₁ ≫ E₁ ≫ u₂.f = c₁ ≫ u₁.f
    rw [← Category.assoc, hE₁, Category.assoc, hc₂.sq.w, ← Category.assoc, he, hc₁.sq.w])
  refine ⟨E, hEf, ?_, ?_, ?_⟩
  ·
    intro T t x y
    apply baseChange_epi (S' := (∀ i : Fin k, Localization.Away (r i))) t
    set π := pullback.fst t (Spec.map (CommRingCat.ofHom (algebraMap S (∀ i : Fin k, Localization.Away (r i))))) with hπdef
    set σ := pullback.snd t (Spec.map (CommRingCat.ofHom (algebraMap S (∀ i : Fin k, Localization.Away (r i))))) with hσdef
    have hπ : π ≫ t = σ ≫ Spec.map (CommRingCat.ofHom (algebraMap S (∀ i : Fin k, Localization.Away (r i)))) := pullback.condition
    have wx : (π ≫ x.1) ≫ u₁.f = σ ≫ Spec.map (CommRingCat.ofHom (algebraMap S (∀ i : Fin k, Localization.Away (r i)))) := by rw [Category.assoc, x.2, hπ]
    have wy : (π ≫ y.1) ≫ u₁.f = σ ≫ Spec.map (CommRingCat.ofHom (algebraMap S (∀ i : Fin k, Localization.Away (r i)))) := by rw [Category.assoc, y.2, hπ]
    let xt : SchemeHomOver σ w₁.f := ⟨hc₁.sq.lift (π ≫ x.1) σ wx, hc₁.sq.lift_snd _ _ _⟩
    let yt : SchemeHomOver σ w₁.f := ⟨hc₁.sq.lift (π ≫ y.1) σ wy, hc₁.sq.lift_snd _ _ _⟩
    have hxt : xt.1 ≫ c₁ = π ≫ x.1 := hc₁.sq.lift_fst _ _ _
    have hyt : yt.1 ≫ c₁ = π ≫ y.1 := hc₁.sq.lift_fst _ _ _
    have A := congrArg Subtype.val (u₁.L.mul_natural t (π ≫ t) π rfl x y)
    rw [GoodReductionJacobian.schemeHomOverComp_coe] at A
    have B : (u₁.L.mul (π ≫ t) (schemeHomOverComp π rfl x) (schemeHomOverComp π rfl y)).1 =
        (w₁.L.mul σ xt yt).1 ≫ c₁ := by
      rw [hc₁.mul]
      exact mul_val_congr u₁.L hπ _ _ _ _
        (show π ≫ x.1 = xt.1 ≫ c₁ by rw [hxt]) (show π ≫ y.1 = yt.1 ≫ c₁ by rw [hyt])
    have C := hψ₁.mul σ xt yt
    have D := fun (X Y : SchemeHomOver t u₂.f) => congrArg Subtype.val (u₂.L.mul_natural t (π ≫ t) π rfl X Y)
    simp only [GoodReductionJacobian.schemeHomOverComp_coe] at D
    show π ≫ (u₁.L.mul t x y).1 ≫ E₁ = π ≫ _
    rw [← Category.assoc π, A, B, Category.assoc, hE₁, C, D]
    exact mul_val_congr u₂.L hπ.symm _ _ _ _
      (show xt.1 ≫ e.hom ≫ c₂ = π ≫ (x.1 ≫ E₁) by rw [← hE₁, ← Category.assoc, hxt, Category.assoc])
      (show yt.1 ≫ e.hom ≫ c₂ = π ≫ (y.1 ≫ E₁) by rw [← hE₁, ← Category.assoc, hyt, Category.assoc])
  ·
    intro i
    apply specMap_epi (S' := (∀ i : Fin k, Localization.Away (r i)))
    show _ ≫ (u₁.P i).1 ≫ E₁ = _
    rw [← Category.assoc, ← hc₁.lev i, Category.assoc, hE₁]
    exact hψ₁.lev i
  ·
    have hloc : LocIso w₁.f ((Scheme.Modules.pullback c₁).obj ((Scheme.Modules.pullback E₁).obj u₂.pol))
        ((Scheme.Modules.pullback c₁).obj u₁.pol) :=
      (LocIso.of_iso ((pullbackCompIso c₁ E₁ u₂.pol).symm ≪≫ (Scheme.Modules.pullbackCongr hE₁).app u₂.pol)).trans
        (hψpol₁.trans (LocIso.of_iso κ₁.symm))
    exact AlgebraicGeometry.Scheme.Modules.locallyIso_of_locallyIso_pullback_pi_localizationAway r hr u₁.f w₁.f c₁ hc₁.sq
      ((Scheme.Modules.pullback E₁).obj u₂.pol) u₁.pol hloc

end
end S_AlgebraicGeometry_PolarisedAbelianScheme_iso_of_iso_of_isPullback_pi_localizationAway_of_three_le
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian open AlgebraicGeometry hiding existsUnique_comp_eq_of_isPullback_of_faithfullyFlat
open scoped TensorProduct

theorem AlgebraicGeometry.PolarisedAbelianScheme.iso_of_iso_of_isPullback_pi_localizationAway_of_three_le
    {g d n : ℕ} (hn : 3 ≤ n) {S : Type} [CommRing S] (hn' : IsUnit ((n : ℕ) : S))
    {k : ℕ} (r : Fin k → S) (hr : Ideal.span (Set.range r) = ⊤)
    [Module.FaithfullyFlat S (∀ i : Fin k, Localization.Away (r i))]
    (u₁ u₂ : PolarisedAbelianScheme g d n S) (w₁ w₂ : PolarisedAbelianScheme g d n (∀ i : Fin k, Localization.Away (r i)))
    (h₁ : PolarisedAbelianScheme.IsPullback (algebraMap S (∀ i : Fin k, Localization.Away (r i))) u₁ w₁)
    (h₂ : PolarisedAbelianScheme.IsPullback (algebraMap S (∀ i : Fin k, Localization.Away (r i))) u₂ w₂)
    (h : PolarisedAbelianScheme.Iso w₁ w₂) :
    PolarisedAbelianScheme.Iso u₁ u₂ := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_iso_of_iso_of_isPullback_pi_localizationAway_of_three_le.solution
end
