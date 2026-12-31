import Vendor.Whole.Dec30.FreeString.Evolve

#print axioms RH.GravityLaw.FreeString.ibp
#print axioms RH.GravityLaw.FreeString.weak_kick
#print axioms RH.GravityLaw.FreeString.duhamel
#print axioms RH.GravityLaw.FreeString.heat_kick_le
#print axioms RH.GravityLaw.FreeString.nearRest_of
#print axioms RH.GravityLaw.FreeString.oneStep_of

example {κ : Type*} (T : RH.GravityLaw.ManyPoints.WaveSystem κ) (N : ℕ) [NeZero N] (h : RH.GravityLaw.FreeString.Spread T N) :
    RH.GravityLaw.FreeString.NearRest T N := RH.GravityLaw.FreeString.nearRest_of T N h

example {κ : Type*} (T : RH.GravityLaw.ManyPoints.WaveSystem κ) (N : ℕ) [NeZero N] (h1 : RH.GravityLaw.FreeString.DefectSmall T N)
    (h2 : RH.GravityLaw.FreeString.Spread T N) : RH.GravityLaw.FreeString.OneStep T N := RH.GravityLaw.FreeString.oneStep_of T N h1 h2
