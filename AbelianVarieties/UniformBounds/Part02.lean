import AbelianVarieties.UniformBounds.RelativeStatements
import AbelianVarieties.UniformBounds.LatticeMarkingStatements

set_option autoImplicit false
namespace AndrePinkZannierTheory
open SiegelZilberPink SiegelEffective

theorem lev_le (g h : ℕ) : lev g ∣ lev (g + h) :=
  Nat.factorial_dvd_factorial (ack_le_ack le_rfl (by omega))

theorem words_of (orb : IsogenyOrbitPairs) (snd : CongruenceSubgroupFrame) : Words := ⟨orb.1, fun g h s hs => ⟨(orb.2 g h s).1, (orb.2 g h s).2.1,
  fun 𝔱 _ e => let ⟨𝔥, a, b⟩ := (orb.2 g h s).2.2 𝔱; ⟨𝔥, a, b.trans e⟩, fun Γ c => (snd g h s hs Γ c).sound⟩⟩

theorem uniform_of (few : FewOptimalAtLevel) (thn : FewOptimalOfBoundedDegree) (snd : CongruenceSubgroupFrame) (cnm : LevelChangeOfCuts) (num : AckermannInequalities) (f1 : OptimalDefectZeroBound) (f2 : IsolatedPointsBound) (f3 : PinkAtFrames) : Uniform := by
  rintro g h M h0 h1 Γ hΓ V hV δ hc s hs _ rfl
  obtain ⟨R, r1, r2, r3, r4, r5⟩ := (num g M δ h0 h1).2 h
  have p : 0 < M * lev (g + h) := Nat.mul_pos h0 (Nat.factorial_pos _)
  have d : lev (g + h) ∣ M * lev (g + h) := Dvd.intro_left _ rfl
  have a := cnm g h _ (few g _ p ((lev_le g h).trans d)).1 (few _ _ p d).1 s hs M δ _ R Γ V (few g M h0 h1).1
    (Dvd.intro _ rfl) hΓ hV hc (fun c => thn g h _ δ V p d c s hs) r1 r2 r3 r4
  have f := snd g h s hs Γ ⟨M, h0, hΓ⟩
  exact ⟨(f1 g h Γ s M _ _ V f hV a r5).1, (f1 g h Γ s M _ _ V f hV a r5).2, f2 g h Γ s M _ _ V f hV a r5,
    f3 g h Γ s M _ _ V f hV a r5⟩

end AndrePinkZannierTheory
