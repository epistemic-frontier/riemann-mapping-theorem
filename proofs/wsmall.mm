
${
  $d A v $.
  $d A w $.
  $d A z $.
  $d B v $.
  $d B w $.
  $d ph x $.
  $d v w $.
  $d v x $.
  $d v y $.
  $d w x $.
  $d w y $.
  $d x z $.
  rmfull068.1 $e |- ( ( ph /\ x e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 } )
    ) -> A : ( 0 ( ball ` ( abs o. - ) ) 1 ) --> CC ) $.
  rmfull068.2 $e |- ( ( ph /\ x e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 } )
    ) -> ( 0 ( ball ` ( abs o. - ) ) 1 ) C_ dom ( CC _D A ) ) $.
  rmfull068.3 $e |- ( ( ph /\ x e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 } )
    ) -> x e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 } ) ) $.
  rmfull068.4 $e |- ( ph -> A : ( 0 ( ball ` ( abs o. - ) ) 1 ) --> CC ) $.
  rmfull068.5 $e |- ( ph -> ( 0 ( ball ` ( abs o. - ) ) 1 ) C_ dom ( CC _D A )
    ) $.
  rmfull068.6 $e |- ( ph -> B e. RR+ ) $.
  rmfull068.7 $e |- ( ( ph /\ x e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 } )
    ) -> ( ps /\ A. v e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 } ) ( ( v =/=
    0 /\ ( abs ` ( v - 0 ) ) < y ) -> ( abs ` ( ( ( w e. ( ( 0 ( ball ` ( abs
    o. - ) ) 1 ) \ { 0 } ) |-> ( ( ( A ` w ) - ( A ` 0 ) ) / ( w - 0 ) ) ) ` v
    ) - ( ( CC _D A ) ` 0 ) ) ) < B ) ) ) $.
  $( Shared derivation using rmrg384, eqbrtrd, fveq2d, rmmbwv, adantr. $)
  rmfull068 $p |- ( ph -> A. x e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 } )
    ( ( abs ` x ) < y -> ( abs ` ( ( z e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \
    { 0 } ) |-> ( ( ( ( A ` z ) - ( A ` 0 ) ) / ( z ^ 2 ) ) - ( ( ( CC _D A )
    ` 0 ) x. ( 1 / z ) ) ) ) ` x ) ) <_ ( B / ( abs ` x ) ) ) ) $=
    wph vx cv cabs cfv vy cv clt wbr vx cv vz cc0 c1 cabs cmin ccom cbl cfv co
      cc0 csn cdif vz cv cA cfv cc0 cA cfv cmin co vz cv c2 cexp co cdiv co
      cc0 cc cA cdv co cfv c1 vz cv cdiv co cmul co cmin co cmpt cfv cabs cfv
      cB vx cv cabs cfv cdiv co cle wbr vx cc0 c1 cabs cmin ccom cbl cfv co
      cc0 csn cdif wph vx cv cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif
      wcel wa vx cv cabs cfv vy cv clt wbr wa vx cv vz cc0 c1 cabs cmin ccom
      cbl cfv co cc0 csn cdif vz cv cA cfv cc0 cA cfv cmin co vz cv c2 cexp co
      cdiv co cc0 cc cA cdv co cfv c1 vz cv cdiv co cmul co cmin co cmpt cfv
      cabs cfv vx cv cA cfv cc0 cA cfv cmin co vx cv c2 cexp co cdiv co cc0 cc
      cA cdv co cfv c1 vx cv cdiv co cmul co cmin co cabs cfv cB vx cv cabs
      cfv cdiv co cle wph vx cv cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif
      wcel wa vx cv cabs cfv vy cv clt wbr wa vx cv vz cc0 c1 cabs cmin ccom
      cbl cfv co cc0 csn cdif vz cv cA cfv cc0 cA cfv cmin co vz cv c2 cexp co
      cdiv co cc0 cc cA cdv co cfv c1 vz cv cdiv co cmul co cmin co cmpt cfv
      vx cv cA cfv cc0 cA cfv cmin co vx cv c2 cexp co cdiv co cc0 cc cA cdv
      co cfv c1 vx cv cdiv co cmul co cmin co cabs wph vx cv cc0 c1 cabs cmin
      ccom cbl cfv co cc0 csn cdif wcel wa vx cv cabs cfv vy cv clt wbr wa vz
      cA vx cv wph vx cv cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif wcel wa
      cc0 c1 cabs cmin ccom cbl cfv co cc cA wf vx cv cabs cfv vy cv clt wbr
      rmfull068.1 adantr wph vx cv cc0 c1 cabs cmin ccom cbl cfv co cc0 csn
      cdif wcel wa cc0 c1 cabs cmin ccom cbl cfv co cc cA cdv co cdm wss vx cv
      cabs cfv vy cv clt wbr rmfull068.2 adantr wph vx cv cc0 c1 cabs cmin
      ccom cbl cfv co cc0 csn cdif wcel wa vx cv cc0 c1 cabs cmin ccom cbl cfv
      co cc0 csn cdif wcel vx cv cabs cfv vy cv clt wbr rmfull068.3 adantr
      rmmbwv fveq2d wph vx cv cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif
      wcel wa vx cv cabs cfv vy cv clt wbr wa vw vv vy cv cB cA vx cv wph vx
      cv cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif wcel wa cc0 c1 cabs
      cmin ccom cbl cfv co cc cA wf vx cv cabs cfv vy cv clt wbr wph cc0 c1
      cabs cmin ccom cbl cfv co cc cA wf vx cv cc0 c1 cabs cmin ccom cbl cfv
      co cc0 csn cdif wcel rmfull068.4 adantr adantr wph vx cv cc0 c1 cabs
      cmin ccom cbl cfv co cc0 csn cdif wcel wa cc0 c1 cabs cmin ccom cbl cfv
      co cc cA cdv co cdm wss vx cv cabs cfv vy cv clt wbr wph cc0 c1 cabs
      cmin ccom cbl cfv co cc cA cdv co cdm wss vx cv cc0 c1 cabs cmin ccom
      cbl cfv co cc0 csn cdif wcel rmfull068.5 adantr adantr wph vx cv cc0 c1
      cabs cmin ccom cbl cfv co cc0 csn cdif wcel wa cB crp wcel vx cv cabs
      cfv vy cv clt wbr wph cB crp wcel vx cv cc0 c1 cabs cmin ccom cbl cfv co
      cc0 csn cdif wcel rmfull068.6 adantr adantr wph vx cv cc0 c1 cabs cmin
      ccom cbl cfv co cc0 csn cdif wcel wa vx cv cabs cfv vy cv clt wbr wa wps
      vv cv cc0 wne vv cv cc0 cmin co cabs cfv vy cv clt wbr wa vv cv vw cc0
      c1 cabs cmin ccom cbl cfv co cc0 csn cdif vw cv cA cfv cc0 cA cfv cmin
      co vw cv cc0 cmin co cdiv co cmpt cfv cc0 cc cA cdv co cfv cmin co cabs
      cfv cB clt wbr wi vv cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif wral
      wph vx cv cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif wcel wa wps vv
      cv cc0 wne vv cv cc0 cmin co cabs cfv vy cv clt wbr wa vv cv vw cc0 c1
      cabs cmin ccom cbl cfv co cc0 csn cdif vw cv cA cfv cc0 cA cfv cmin co
      vw cv cc0 cmin co cdiv co cmpt cfv cc0 cc cA cdv co cfv cmin co cabs cfv
      cB clt wbr wi vv cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif wral wa
      vx cv cabs cfv vy cv clt wbr rmfull068.7 adantr simprd wph vx cv cc0 c1
      cabs cmin ccom cbl cfv co cc0 csn cdif wcel wa vx cv cc0 c1 cabs cmin
      ccom cbl cfv co cc0 csn cdif wcel vx cv cabs cfv vy cv clt wbr wph vx cv
      cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif wcel simpr adantr wph vx
      cv cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif wcel wa vx cv cabs cfv
      vy cv clt wbr simpr rmanwraw eqbrtrd rmrg384 $.
$}
${
  $d x j d w u $.
  $d x F $.
  $d x T $.
  $d j F $.
  $d j T $.
  $d d F $.
  $d d T $.
  $d w F $.
  $d w T $.
  $d u F $.
  $d u T $.
  rmanwsmall.1 $e |- ( ph -> F : ( 0 ( ball ` ( abs o. - ) ) 1 ) --> CC ) $.
  rmanwsmall.2 $e |- ( ph -> ( 0 ( ball ` ( abs o. - ) ) 1 ) C_ dom ( CC _D F
    ) ) $.
  rmanwsmall.3 $e |- ( ph -> T e. RR+ ) $.
  $( On a punctured neighborhood of zero the regularized kernel is bounded by
    an arbitrarily small constant divided by the modulus. $)
  rmanwsmall $p |- ( ph -> E. d e. RR+ A. j e. ( ( 0 ( ball ` ( abs o. - ) ) 1
    ) \ { 0 } ) ( ( abs ` j ) < d -> ( abs ` ( ( x e. ( ( 0 ( ball ` ( abs o.
    - ) ) 1 ) \ { 0 } ) |-> ( ( ( ( F ` x ) - ( F ` 0 ) ) / ( x ^ 2 ) ) - ( (
    ( CC _D F ) ` 0 ) x. ( 1 / x ) ) ) ) ` j ) ) <_ ( T / ( abs ` j ) ) ) ) $=
    wph cc0 c1 cabs cmin ccom cbl cfv co cc cF wf cc0 c1 cabs cmin ccom cbl
      cfv co cc cF cdv co cdm wss cT crp wcel vj cv cabs cfv vd cv clt wbr vj
      cv vx cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif vx cv cF cfv cc0 cF
      cfv cmin co vx cv c2 cexp co cdiv co cc0 cc cF cdv co cfv c1 vx cv cdiv
      co cmul co cmin co cmpt cfv cabs cfv cT vj cv cabs cfv cdiv co cle wbr
      wi vj cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif wral vd crp wrex
      rmanwsmall.1 rmanwsmall.2 rmanwsmall.3 cc0 c1 cabs cmin ccom cbl cfv co
      cc cF wf cc0 c1 cabs cmin ccom cbl cfv co cc cF cdv co cdm wss cT crp
      wcel w3a vu cv cc0 wne vu cv cc0 cmin co cabs cfv vd cv clt wbr wa vu cv
      vw cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif vw cv cF cfv cc0 cF cfv
      cmin co vw cv cc0 cmin co cdiv co cmpt cfv cc0 cc cF cdv co cfv cmin co
      cabs cfv cT clt wbr wi vu cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif
      wral vj cv cabs cfv vd cv clt wbr vj cv vx cc0 c1 cabs cmin ccom cbl cfv
      co cc0 csn cdif vx cv cF cfv cc0 cF cfv cmin co vx cv c2 cexp co cdiv co
      cc0 cc cF cdv co cfv c1 vx cv cdiv co cmul co cmin co cmpt cfv cabs cfv
      cT vj cv cabs cfv cdiv co cle wbr wi vj cc0 c1 cabs cmin ccom cbl cfv co
      cc0 csn cdif wral vd crp cc0 c1 cabs cmin ccom cbl cfv co cc cF wf cc0
      c1 cabs cmin ccom cbl cfv co cc cF cdv co cdm wss cT crp wcel w3a vd cv
      crp wcel vu cv cc0 wne vu cv cc0 cmin co cabs cfv vd cv clt wbr wa vu cv
      vw cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif vw cv cF cfv cc0 cF cfv
      cmin co vw cv cc0 cmin co cdiv co cmpt cfv cc0 cc cF cdv co cfv cmin co
      cabs cfv cT clt wbr wi vu cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif
      wral wa wa vd cv crp wcel vj vd vx vw vu cF cT cc0 c1 cabs cmin ccom cbl
      cfv co cc cF wf cc0 c1 cabs cmin ccom cbl cfv co cc cF cdv co cdm wss cT
      crp wcel w3a vd cv crp wcel vu cv cc0 wne vu cv cc0 cmin co cabs cfv vd
      cv clt wbr wa vu cv vw cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif vw
      cv cF cfv cc0 cF cfv cmin co vw cv cc0 cmin co cdiv co cmpt cfv cc0 cc
      cF cdv co cfv cmin co cabs cfv cT clt wbr wi vu cc0 c1 cabs cmin ccom
      cbl cfv co cc0 csn cdif wral wa wa cc0 c1 cabs cmin ccom cbl cfv co cc
      cF wf vj cv cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif wcel cc0 c1
      cabs cmin ccom cbl cfv co cc cF wf cc0 c1 cabs cmin ccom cbl cfv co cc
      cF cdv co cdm wss cT crp wcel w3a cc0 c1 cabs cmin ccom cbl cfv co cc cF
      wf vd cv crp wcel vu cv cc0 wne vu cv cc0 cmin co cabs cfv vd cv clt wbr
      wa vu cv vw cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif vw cv cF cfv
      cc0 cF cfv cmin co vw cv cc0 cmin co cdiv co cmpt cfv cc0 cc cF cdv co
      cfv cmin co cabs cfv cT clt wbr wi vu cc0 c1 cabs cmin ccom cbl cfv co
      cc0 csn cdif wral wa cc0 c1 cabs cmin ccom cbl cfv co cc cF wf cc0 c1
      cabs cmin ccom cbl cfv co cc cF cdv co cdm wss cT crp wcel simp1 adantr
      adantr cc0 c1 cabs cmin ccom cbl cfv co cc cF wf cc0 c1 cabs cmin ccom
      cbl cfv co cc cF cdv co cdm wss cT crp wcel w3a vd cv crp wcel vu cv cc0
      wne vu cv cc0 cmin co cabs cfv vd cv clt wbr wa vu cv vw cc0 c1 cabs
      cmin ccom cbl cfv co cc0 csn cdif vw cv cF cfv cc0 cF cfv cmin co vw cv
      cc0 cmin co cdiv co cmpt cfv cc0 cc cF cdv co cfv cmin co cabs cfv cT
      clt wbr wi vu cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif wral wa wa
      cc0 c1 cabs cmin ccom cbl cfv co cc cF cdv co cdm wss vj cv cc0 c1 cabs
      cmin ccom cbl cfv co cc0 csn cdif wcel cc0 c1 cabs cmin ccom cbl cfv co
      cc cF wf cc0 c1 cabs cmin ccom cbl cfv co cc cF cdv co cdm wss cT crp
      wcel w3a cc0 c1 cabs cmin ccom cbl cfv co cc cF cdv co cdm wss vd cv crp
      wcel vu cv cc0 wne vu cv cc0 cmin co cabs cfv vd cv clt wbr wa vu cv vw
      cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif vw cv cF cfv cc0 cF cfv
      cmin co vw cv cc0 cmin co cdiv co cmpt cfv cc0 cc cF cdv co cfv cmin co
      cabs cfv cT clt wbr wi vu cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif
      wral wa cc0 c1 cabs cmin ccom cbl cfv co cc cF wf cc0 c1 cabs cmin ccom
      cbl cfv co cc cF cdv co cdm wss cT crp wcel simp2 adantr adantr cc0 c1
      cabs cmin ccom cbl cfv co cc cF wf cc0 c1 cabs cmin ccom cbl cfv co cc
      cF cdv co cdm wss cT crp wcel w3a vd cv crp wcel vu cv cc0 wne vu cv cc0
      cmin co cabs cfv vd cv clt wbr wa vu cv vw cc0 c1 cabs cmin ccom cbl cfv
      co cc0 csn cdif vw cv cF cfv cc0 cF cfv cmin co vw cv cc0 cmin co cdiv
      co cmpt cfv cc0 cc cF cdv co cfv cmin co cabs cfv cT clt wbr wi vu cc0
      c1 cabs cmin ccom cbl cfv co cc0 csn cdif wral wa wa vj cv cc0 c1 cabs
      cmin ccom cbl cfv co cc0 csn cdif wcel simpr cc0 c1 cabs cmin ccom cbl
      cfv co cc cF wf cc0 c1 cabs cmin ccom cbl cfv co cc cF cdv co cdm wss cT
      crp wcel w3a cc0 c1 cabs cmin ccom cbl cfv co cc cF wf vd cv crp wcel vu
      cv cc0 wne vu cv cc0 cmin co cabs cfv vd cv clt wbr wa vu cv vw cc0 c1
      cabs cmin ccom cbl cfv co cc0 csn cdif vw cv cF cfv cc0 cF cfv cmin co
      vw cv cc0 cmin co cdiv co cmpt cfv cc0 cc cF cdv co cfv cmin co cabs cfv
      cT clt wbr wi vu cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif wral wa
      cc0 c1 cabs cmin ccom cbl cfv co cc cF wf cc0 c1 cabs cmin ccom cbl cfv
      co cc cF cdv co cdm wss cT crp wcel simp1 adantr cc0 c1 cabs cmin ccom
      cbl cfv co cc cF wf cc0 c1 cabs cmin ccom cbl cfv co cc cF cdv co cdm
      wss cT crp wcel w3a cc0 c1 cabs cmin ccom cbl cfv co cc cF cdv co cdm
      wss vd cv crp wcel vu cv cc0 wne vu cv cc0 cmin co cabs cfv vd cv clt
      wbr wa vu cv vw cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif vw cv cF
      cfv cc0 cF cfv cmin co vw cv cc0 cmin co cdiv co cmpt cfv cc0 cc cF cdv
      co cfv cmin co cabs cfv cT clt wbr wi vu cc0 c1 cabs cmin ccom cbl cfv
      co cc0 csn cdif wral wa cc0 c1 cabs cmin ccom cbl cfv co cc cF wf cc0 c1
      cabs cmin ccom cbl cfv co cc cF cdv co cdm wss cT crp wcel simp2 adantr
      cc0 c1 cabs cmin ccom cbl cfv co cc cF wf cc0 c1 cabs cmin ccom cbl cfv
      co cc cF cdv co cdm wss cT crp wcel w3a cT crp wcel vd cv crp wcel vu cv
      cc0 wne vu cv cc0 cmin co cabs cfv vd cv clt wbr wa vu cv vw cc0 c1 cabs
      cmin ccom cbl cfv co cc0 csn cdif vw cv cF cfv cc0 cF cfv cmin co vw cv
      cc0 cmin co cdiv co cmpt cfv cc0 cc cF cdv co cfv cmin co cabs cfv cT
      clt wbr wi vu cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif wral wa cc0
      c1 cabs cmin ccom cbl cfv co cc cF wf cc0 c1 cabs cmin ccom cbl cfv co
      cc cF cdv co cdm wss cT crp wcel simp3 adantr cc0 c1 cabs cmin ccom cbl
      cfv co cc cF wf cc0 c1 cabs cmin ccom cbl cfv co cc cF cdv co cdm wss cT
      crp wcel w3a vd cv crp wcel vu cv cc0 wne vu cv cc0 cmin co cabs cfv vd
      cv clt wbr wa vu cv vw cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif vw
      cv cF cfv cc0 cF cfv cmin co vw cv cc0 cmin co cdiv co cmpt cfv cc0 cc
      cF cdv co cfv cmin co cabs cfv cT clt wbr wi vu cc0 c1 cabs cmin ccom
      cbl cfv co cc0 csn cdif wral wa wa vd cv crp wcel vu cv cc0 wne vu cv
      cc0 cmin co cabs cfv vd cv clt wbr wa vu cv vw cc0 c1 cabs cmin ccom cbl
      cfv co cc0 csn cdif vw cv cF cfv cc0 cF cfv cmin co vw cv cc0 cmin co
      cdiv co cmpt cfv cc0 cc cF cdv co cfv cmin co cabs cfv cT clt wbr wi vu
      cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif wral wa vj cv cc0 c1 cabs
      cmin ccom cbl cfv co cc0 csn cdif wcel cc0 c1 cabs cmin ccom cbl cfv co
      cc cF wf cc0 c1 cabs cmin ccom cbl cfv co cc cF cdv co cdm wss cT crp
      wcel w3a vd cv crp wcel vu cv cc0 wne vu cv cc0 cmin co cabs cfv vd cv
      clt wbr wa vu cv vw cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif vw cv
      cF cfv cc0 cF cfv cmin co vw cv cc0 cmin co cdiv co cmpt cfv cc0 cc cF
      cdv co cfv cmin co cabs cfv cT clt wbr wi vu cc0 c1 cabs cmin ccom cbl
      cfv co cc0 csn cdif wral wa simpr adantr rmfull068 cc0 c1 cabs cmin ccom
      cbl cfv co cc cF wf cc0 c1 cabs cmin ccom cbl cfv co cc cF cdv co cdm
      wss cT crp wcel w3a vw vu cc0 c1 cabs cmin ccom cbl cfv co cc0 cT cF vd
      cc0 c1 cabs cmin ccom cbl cfv co cc cF wf cc0 c1 cabs cmin ccom cbl cfv
      co cc cF cdv co cdm wss cT crp wcel w3a rmts206 cc0 c1 cabs cmin ccom
      cbl cfv co cc cF wf cc0 c1 cabs cmin ccom cbl cfv co cc cF cdv co cdm
      wss cT crp wcel simp1 cc0 c1 cabs cmin ccom cbl cfv co cc cF wf cc0 c1
      cabs cmin ccom cbl cfv co cc cF cdv co cdm wss cT crp wcel simp2 cc0 cc0
      c1 cabs cmin ccom cbl cfv co wcel cc0 c1 cabs cmin ccom cbl cfv co cc cF
      wf cc0 c1 cabs cmin ccom cbl cfv co cc cF cdv co cdm wss cT crp wcel w3a
      rmdkb0 a1i cc0 c1 cabs cmin ccom cbl cfv co cc cF wf cc0 c1 cabs cmin
      ccom cbl cfv co cc cF cdv co cdm wss cT crp wcel simp3 rmangapprox
      reximddv syl3anc $.
$}
