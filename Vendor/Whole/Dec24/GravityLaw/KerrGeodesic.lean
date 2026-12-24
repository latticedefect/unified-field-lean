import Vendor.Whole.Dec24.GravityLaw.KerrGeodesic.Principal
import Vendor.Whole.Dec24.GravityLaw.KerrGeodesic.Photon
import Vendor.Whole.Dec24.GravityLaw.KerrGeodesic.Isco

/-!
# Geodesics of the rotating hole

* `KerrGeodesic.General`: the geodesic equation in momentum form for any metric field; the charge of a Killing field and the norm of the
  velocity are constant along a geodesic.
* `KerrGeodesic.Kerr`: the momenta and forces of the Kerr metric in Boyer–Lindquist and in ingoing coordinates.
* `KerrGeodesic.Principal`: the principal null rays, with the tortoise coordinate of `RH.KerrComplexTime` as their time.
* `KerrGeodesic.Photon`: the circular photon orbits are the solutions of `YangMills.KerrOrbits.PhotonOrbit`.
* `KerrGeodesic.Carter`: energy, angular momentum, rest mass and Carter's constant; the separated radial and polar equations.
* `KerrGeodesic.Schwarzschild`: the photon sphere `r = 3M`, the circular orbits of matter, the radial potential.
* `KerrGeodesic.Isco`: a circular orbit of matter is stable exactly above `r = 6M`.

On the proof path: gives the orbit radii and the time coordinate of the record as consequences of the geodesic equation of the metric.
-/
