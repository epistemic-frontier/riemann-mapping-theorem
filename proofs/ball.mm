${
  rmanbd.a $e |- ( ph -> A e. CC ) $.
  rmanbd.r $e |- ( ph -> R e. RR+ ) $.
  $( A point on the boundary witnesses proper inclusion in the plane. $)
  rmanbpss $p |- ( ph -> ( A ( ball ` ( abs o. - ) ) R ) C. CC ) $=
    wph cA cR cabs cmin ccom cbl cfv co cc cA cR caddc co wph cA cR rmanbd.a
      rmanbd.r rmanbss wph cA cR rmanbd.a wph cR rmanbd.r rpcnd addcld wph cA
      cR caddc co cA cR cabs cmin ccom cbl cfv co wcel cR cR clt wbr wph cR
      wph cR rmanbd.r rpred ltnrd wph cA cR caddc co cA cR cabs cmin ccom cbl
      cfv co wcel cA cR caddc co cA cmin co cabs cfv cR clt wbr cR cR clt wbr
      wph cA cR cA cR caddc co rmanbd.a rmanbd.r wph cA cR rmanbd.a wph cR
      rmanbd.r rpcnd addcld rmanbel wph cA cR caddc co cA cmin co cabs cfv cR
      cR clt wph cA cR caddc co cA cmin co cabs cfv cR cabs cfv cR wph cA cR
      caddc co cA cmin co cR cabs wph cA cR rmanbd.a wph cR rmanbd.r rpcnd
      pncan2d fveq2d wph cR wph cR rmanbd.r rpred wph cR rmanbd.r rpge0d
      absidd eqtrd breq1d bitrd mtbird ssnelpssd $.
  $( An open ball of positive real radius is a nonempty, simply connected,
    proper open subset of the complex plane. $)
  rmanbdom $p |- ( ph -> ( ( ( A ( ball ` ( abs o. - ) ) R ) e. ( TopOpen `
    CCfld ) /\ ( A ( ball ` ( abs o. - ) ) R ) C. CC ) /\ ( ( A ( ball ` ( abs
    o. - ) ) R ) =/= (/) /\ ( ( TopOpen ` CCfld ) |`t ( A ( ball ` ( abs o. -
    ) ) R ) ) e. SConn ) ) ) $=
    wph cA cR cabs cmin ccom cbl cfv co ccnfld ctopn cfv wcel cA cR cabs cmin
      ccom cbl cfv co cc wpss wa cA cR cabs cmin ccom cbl cfv co c0 wne ccnfld
      ctopn cfv cA cR cabs cmin ccom cbl cfv co crest co csconn wcel wa wph cA
      cR cabs cmin ccom cbl cfv co ccnfld ctopn cfv wcel cA cR cabs cmin ccom
      cbl cfv co cc wpss wph cA cR rmanbd.a rmanbd.r rmanbop wph cA cR
      rmanbd.a rmanbd.r rmanbpss jca wph cA cR cabs cmin ccom cbl cfv co c0
      wne ccnfld ctopn cfv cA cR cabs cmin ccom cbl cfv co crest co csconn
      wcel wph cA cR cabs cmin ccom cbl cfv co cA wph cA cR rmanbd.a rmanbd.r
      rmanbctr ne0d wph cA cR rmanbd.a rmanbd.r rmanbsconn jca jca $.
$}

${
  $d z A $.
  $d z R $.
  $d z X $.
  rmanbiff.a $e |- ( ph -> A e. CC ) $.
  rmanbiff.r $e |- ( ph -> R e. RR+ ) $.
  rmanbiff.x $e |- ( ph -> X e. CC ) $.
  $( A complex number is in the ball exactly when its normalized coordinate is
    in the unit disk. $)
  rmanbiff $p |- ( ph -> ( X e. ( A ( ball ` ( abs o. - ) ) R ) <-> ( ( X - A
    ) / R ) e. { z e. CC | ( abs ` z ) < 1 } ) ) $=
    wph cX cA cR cabs cmin ccom cbl cfv co wcel cX cA cmin co cR cdiv co cc
      wcel cX cA cmin co cR cdiv co cabs cfv c1 clt wbr wa cX cA cmin co cR
      cdiv co vz cv cabs cfv c1 clt wbr vz cc crab wcel wph cX cA cR cabs cmin
      ccom cbl cfv co wcel cX cA cmin co cR cdiv co cabs cfv c1 clt wbr cX cA
      cmin co cR cdiv co cc wcel cX cA cmin co cR cdiv co cabs cfv c1 clt wbr
      wa wph cA cR cX rmanbiff.a rmanbiff.r rmanbiff.x rmanbnorm wph cX cA
      cmin co cR cdiv co cc wcel cX cA cmin co cR cdiv co cabs cfv c1 clt wbr
      wph cX cA cmin co cR wph cX cA rmanbiff.x rmanbiff.a subcld wph cR
      rmanbiff.r rpcnd wph cR rmanbiff.r rpne0d divcld biantrurd bitrd cX cA
      cmin co cR cdiv co vz cv cabs cfv c1 clt wbr vz cc crab wcel cX cA cmin
      co cR cdiv co cc wcel cX cA cmin co cR cdiv co cabs cfv c1 clt wbr wa wb
      wph vz cX cA cmin co cR cdiv co rmdkel a1i bitr4d $.
$}

${
  $d x y z $.
  $d x ph $.
  $d x A $.
  $d x R $.
  $d y ph $.
  $d y A $.
  $d y R $.
  $d z A $.
  $d z R $.
  rmanball.a $e |- ( ph -> A e. CC ) $.
  rmanball.r $e |- ( ph -> R e. RR+ ) $.
  $( The normalized coordinate maps the ball into the unit disk. $)
  rmanbf $p |- ( ph -> ( x e. ( A ( ball ` ( abs o. - ) ) R ) |-> ( ( x - A )
    / R ) ) : ( A ( ball ` ( abs o. - ) ) R ) --> { z e. CC | ( abs ` z ) < 1
    } ) $=
    wph vx cA cR cabs cmin ccom cbl cfv co vx cv cA cmin co cR cdiv co vz cv
      cabs cfv c1 clt wbr vz cc crab wph vx cv cA cR cabs cmin ccom cbl cfv co
      wcel wa vx cv cA cR cabs cmin ccom cbl cfv co wcel vx cv cA cmin co cR
      cdiv co vz cv cabs cfv c1 clt wbr vz cc crab wcel wph vx cv cA cR cabs
      cmin ccom cbl cfv co wcel simpr wph vx cv cA cR cabs cmin ccom cbl cfv
      co wcel wa vz cA cR vx cv wph cA cc wcel vx cv cA cR cabs cmin ccom cbl
      cfv co wcel rmanball.a adantr wph cR crp wcel vx cv cA cR cabs cmin ccom
      cbl cfv co wcel rmanball.r adantr wph cA cR cabs cmin ccom cbl cfv co cc
      vx cv wph cA cR rmanball.a rmanball.r rmanbss sselda rmanbiff mpbid
      fmpttd $.
  $( The inverse affine map carries the unit disk into the ball. $)
  rmanbg $p |- ( ph -> ( y e. { z e. CC | ( abs ` z ) < 1 } |-> ( A + ( R x. y
    ) ) ) : { z e. CC | ( abs ` z ) < 1 } --> ( A ( ball ` ( abs o. - ) ) R )
    ) $=
    wph vy vz cv cabs cfv c1 clt wbr vz cc crab cA cR vy cv cmul co caddc co
      cA cR cabs cmin ccom cbl cfv co wph vy cv vz cv cabs cfv c1 clt wbr vz
      cc crab wcel wa cA cR vy cv cmul co caddc co cA cR cabs cmin ccom cbl
      cfv co wcel cA cR vy cv cmul co caddc co cA cmin co cR cdiv co vz cv
      cabs cfv c1 clt wbr vz cc crab wcel wph vy cv vz cv cabs cfv c1 clt wbr
      vz cc crab wcel wa cA cR vy cv cmul co caddc co cA cmin co cR cdiv co vy
      cv vz cv cabs cfv c1 clt wbr vz cc crab wph vy cv vz cv cabs cfv c1 clt
      wbr vz cc crab wcel wa cA cR vy cv wph cA cc wcel vy cv vz cv cabs cfv
      c1 clt wbr vz cc crab wcel rmanball.a adantr wph vy cv vz cv cabs cfv c1
      clt wbr vz cc crab wcel wa cR wph cR crp wcel vy cv vz cv cabs cfv c1
      clt wbr vz cc crab wcel rmanball.r adantr rpcnd wph vy cv vz cv cabs cfv
      c1 clt wbr vz cc crab wcel wa cR wph cR crp wcel vy cv vz cv cabs cfv c1
      clt wbr vz cc crab wcel rmanball.r adantr rpne0d vy cv vz cv cabs cfv c1
      clt wbr vz cc crab wcel vy cv cc wcel wph vy cv vz cv cabs cfv c1 clt
      wbr vz cc crab wcel vy cv cc wcel vy cv cabs cfv c1 clt wbr vz vy cv
      rmdkel simplbi adantl rmannormid wph vy cv vz cv cabs cfv c1 clt wbr vz
      cc crab wcel simpr eqeltrd wph vy cv vz cv cabs cfv c1 clt wbr vz cc
      crab wcel wa vz cA cR cA cR vy cv cmul co caddc co wph cA cc wcel vy cv
      vz cv cabs cfv c1 clt wbr vz cc crab wcel rmanball.a adantr wph cR crp
      wcel vy cv vz cv cabs cfv c1 clt wbr vz cc crab wcel rmanball.r adantr
      wph vy cv vz cv cabs cfv c1 clt wbr vz cc crab wcel wa cA cR vy cv cmul
      co wph cA cc wcel vy cv vz cv cabs cfv c1 clt wbr vz cc crab wcel
      rmanball.a adantr wph vy cv vz cv cabs cfv c1 clt wbr vz cc crab wcel wa
      cR vy cv wph vy cv vz cv cabs cfv c1 clt wbr vz cc crab wcel wa cR wph
      cR crp wcel vy cv vz cv cabs cfv c1 clt wbr vz cc crab wcel rmanball.r
      adantr rpcnd vy cv vz cv cabs cfv c1 clt wbr vz cc crab wcel vy cv cc
      wcel wph vy cv vz cv cabs cfv c1 clt wbr vz cc crab wcel vy cv cc wcel
      vy cv cabs cfv c1 clt wbr vz vy cv rmdkel simplbi adantl mulcld addcld
      rmanbiff mpbird fmpttd $.
  $( The normalization followed by its affine inverse is the identity on the
    source ball. $)
  rmanbgf $p |- ( ph -> ( ( y e. { z e. CC | ( abs ` z ) < 1 } |-> ( A + ( R
    x. y ) ) ) o. ( x e. ( A ( ball ` ( abs o. - ) ) R ) |-> ( ( x - A ) / R )
    ) ) = ( _I |` ( A ( ball ` ( abs o. - ) ) R ) ) ) $=
    wph vy vz cv cabs cfv c1 clt wbr vz cc crab cA cR vy cv cmul co caddc co
      cmpt vx cA cR cabs cmin ccom cbl cfv co vx cv cA cmin co cR cdiv co cmpt
      ccom vx cA cR cabs cmin ccom cbl cfv co vx cv cmpt cid cA cR cabs cmin
      ccom cbl cfv co cres wph vy vz cv cabs cfv c1 clt wbr vz cc crab cA cR
      vy cv cmul co caddc co cmpt vx cA cR cabs cmin ccom cbl cfv co vx cv cA
      cmin co cR cdiv co cmpt ccom vx cA cR cabs cmin ccom cbl cfv co cA cR vx
      cv cA cmin co cR cdiv co cmul co caddc co cmpt vx cA cR cabs cmin ccom
      cbl cfv co vx cv cmpt wph vx vy cA cR cabs cmin ccom cbl cfv co vz cv
      cabs cfv c1 clt wbr vz cc crab vx cv cA cmin co cR cdiv co cA cR vy cv
      cmul co caddc co cA cR vx cv cA cmin co cR cdiv co cmul co caddc co vx
      cA cR cabs cmin ccom cbl cfv co vx cv cA cmin co cR cdiv co cmpt vy vz
      cv cabs cfv c1 clt wbr vz cc crab cA cR vy cv cmul co caddc co cmpt wph
      vx cv cA cR cabs cmin ccom cbl cfv co wcel wa vx cv cA cR cabs cmin ccom
      cbl cfv co wcel vx cv cA cmin co cR cdiv co vz cv cabs cfv c1 clt wbr vz
      cc crab wcel wph vx cv cA cR cabs cmin ccom cbl cfv co wcel simpr wph vx
      cv cA cR cabs cmin ccom cbl cfv co wcel wa vz cA cR vx cv wph cA cc wcel
      vx cv cA cR cabs cmin ccom cbl cfv co wcel rmanball.a adantr wph cR crp
      wcel vx cv cA cR cabs cmin ccom cbl cfv co wcel rmanball.r adantr wph cA
      cR cabs cmin ccom cbl cfv co cc vx cv wph cA cR rmanball.a rmanball.r
      rmanbss sselda rmanbiff mpbid vx cA cR cabs cmin ccom cbl cfv co vx cv
      cA cmin co cR cdiv co cmpt vx cA cR cabs cmin ccom cbl cfv co vx cv cA
      cmin co cR cdiv co cmpt wceq wph vx cA cR cabs cmin ccom cbl cfv co vx
      cv cA cmin co cR cdiv co cmpt eqid a1i vy vz cv cabs cfv c1 clt wbr vz
      cc crab cA cR vy cv cmul co caddc co cmpt vy vz cv cabs cfv c1 clt wbr
      vz cc crab cA cR vy cv cmul co caddc co cmpt wceq wph vy vz cv cabs cfv
      c1 clt wbr vz cc crab cA cR vy cv cmul co caddc co cmpt eqid a1i vy cv
      vx cv cA cmin co cR cdiv co wceq cR vy cv cmul co cR vx cv cA cmin co cR
      cdiv co cmul co cA caddc vy cv vx cv cA cmin co cR cdiv co cR cmul oveq2
      oveq2d fmptco wph vx cA cR cabs cmin ccom cbl cfv co cA cR vx cv cA cmin
      co cR cdiv co cmul co caddc co vx cv wph vx cv cA cR cabs cmin ccom cbl
      cfv co wcel wa cA cR vx cv wph cA cc wcel vx cv cA cR cabs cmin ccom cbl
      cfv co wcel rmanball.a adantr wph vx cv cA cR cabs cmin ccom cbl cfv co
      wcel wa cR wph cR crp wcel vx cv cA cR cabs cmin ccom cbl cfv co wcel
      rmanball.r adantr rpcnd wph vx cv cA cR cabs cmin ccom cbl cfv co wcel
      wa cR wph cR crp wcel vx cv cA cR cabs cmin ccom cbl cfv co wcel
      rmanball.r adantr rpne0d wph cA cR cabs cmin ccom cbl cfv co cc vx cv
      wph cA cR rmanball.a rmanball.r rmanbss sselda rmanlinid mpteq2dva eqtrd
      vx cA cR cabs cmin ccom cbl cfv co mptresid eqtr4di $.
  $( The affine inverse followed by normalization is the identity on the unit
    disk. $)
  rmanbfg $p |- ( ph -> ( ( x e. ( A ( ball ` ( abs o. - ) ) R ) |-> ( ( x - A
    ) / R ) ) o. ( y e. { z e. CC | ( abs ` z ) < 1 } |-> ( A + ( R x. y ) ) )
    ) = ( _I |` { z e. CC | ( abs ` z ) < 1 } ) ) $=
    wph vx cA cR cabs cmin ccom cbl cfv co vx cv cA cmin co cR cdiv co cmpt vy
      vz cv cabs cfv c1 clt wbr vz cc crab cA cR vy cv cmul co caddc co cmpt
      ccom vy vz cv cabs cfv c1 clt wbr vz cc crab vy cv cmpt cid vz cv cabs
      cfv c1 clt wbr vz cc crab cres wph vx cA cR cabs cmin ccom cbl cfv co vx
      cv cA cmin co cR cdiv co cmpt vy vz cv cabs cfv c1 clt wbr vz cc crab cA
      cR vy cv cmul co caddc co cmpt ccom vy vz cv cabs cfv c1 clt wbr vz cc
      crab cA cR vy cv cmul co caddc co cA cmin co cR cdiv co cmpt vy vz cv
      cabs cfv c1 clt wbr vz cc crab vy cv cmpt wph vy vx vz cv cabs cfv c1
      clt wbr vz cc crab cA cR cabs cmin ccom cbl cfv co cA cR vy cv cmul co
      caddc co vx cv cA cmin co cR cdiv co cA cR vy cv cmul co caddc co cA
      cmin co cR cdiv co vy vz cv cabs cfv c1 clt wbr vz cc crab cA cR vy cv
      cmul co caddc co cmpt vx cA cR cabs cmin ccom cbl cfv co vx cv cA cmin
      co cR cdiv co cmpt wph vy cv vz cv cabs cfv c1 clt wbr vz cc crab wcel
      wa cA cR vy cv cmul co caddc co cA cR cabs cmin ccom cbl cfv co wcel cA
      cR vy cv cmul co caddc co cA cmin co cR cdiv co vz cv cabs cfv c1 clt
      wbr vz cc crab wcel wph vy cv vz cv cabs cfv c1 clt wbr vz cc crab wcel
      wa cA cR vy cv cmul co caddc co cA cmin co cR cdiv co vy cv vz cv cabs
      cfv c1 clt wbr vz cc crab wph vy cv vz cv cabs cfv c1 clt wbr vz cc crab
      wcel wa cA cR vy cv wph cA cc wcel vy cv vz cv cabs cfv c1 clt wbr vz cc
      crab wcel rmanball.a adantr wph vy cv vz cv cabs cfv c1 clt wbr vz cc
      crab wcel wa cR wph cR crp wcel vy cv vz cv cabs cfv c1 clt wbr vz cc
      crab wcel rmanball.r adantr rpcnd wph vy cv vz cv cabs cfv c1 clt wbr vz
      cc crab wcel wa cR wph cR crp wcel vy cv vz cv cabs cfv c1 clt wbr vz cc
      crab wcel rmanball.r adantr rpne0d vy cv vz cv cabs cfv c1 clt wbr vz cc
      crab wcel vy cv cc wcel wph vy cv vz cv cabs cfv c1 clt wbr vz cc crab
      wcel vy cv cc wcel vy cv cabs cfv c1 clt wbr vz vy cv rmdkel simplbi
      adantl rmannormid wph vy cv vz cv cabs cfv c1 clt wbr vz cc crab wcel
      simpr eqeltrd wph vy cv vz cv cabs cfv c1 clt wbr vz cc crab wcel wa vz
      cA cR cA cR vy cv cmul co caddc co wph cA cc wcel vy cv vz cv cabs cfv
      c1 clt wbr vz cc crab wcel rmanball.a adantr wph cR crp wcel vy cv vz cv
      cabs cfv c1 clt wbr vz cc crab wcel rmanball.r adantr wph vy cv vz cv
      cabs cfv c1 clt wbr vz cc crab wcel wa cA cR vy cv cmul co wph cA cc
      wcel vy cv vz cv cabs cfv c1 clt wbr vz cc crab wcel rmanball.a adantr
      wph vy cv vz cv cabs cfv c1 clt wbr vz cc crab wcel wa cR vy cv wph vy
      cv vz cv cabs cfv c1 clt wbr vz cc crab wcel wa cR wph cR crp wcel vy cv
      vz cv cabs cfv c1 clt wbr vz cc crab wcel rmanball.r adantr rpcnd vy cv
      vz cv cabs cfv c1 clt wbr vz cc crab wcel vy cv cc wcel wph vy cv vz cv
      cabs cfv c1 clt wbr vz cc crab wcel vy cv cc wcel vy cv cabs cfv c1 clt
      wbr vz vy cv rmdkel simplbi adantl mulcld addcld rmanbiff mpbird vy vz
      cv cabs cfv c1 clt wbr vz cc crab cA cR vy cv cmul co caddc co cmpt vy
      vz cv cabs cfv c1 clt wbr vz cc crab cA cR vy cv cmul co caddc co cmpt
      wceq wph vy vz cv cabs cfv c1 clt wbr vz cc crab cA cR vy cv cmul co
      caddc co cmpt eqid a1i vx cA cR cabs cmin ccom cbl cfv co vx cv cA cmin
      co cR cdiv co cmpt vx cA cR cabs cmin ccom cbl cfv co vx cv cA cmin co
      cR cdiv co cmpt wceq wph vx cA cR cabs cmin ccom cbl cfv co vx cv cA
      cmin co cR cdiv co cmpt eqid a1i vx cv cA cR vy cv cmul co caddc co wceq
      vx cv cA cmin co cA cR vy cv cmul co caddc co cA cmin co cR cdiv vx cv
      cA cR vy cv cmul co caddc co cA cmin oveq1 oveq1d fmptco wph vy vz cv
      cabs cfv c1 clt wbr vz cc crab cA cR vy cv cmul co caddc co cA cmin co
      cR cdiv co vy cv wph vy cv vz cv cabs cfv c1 clt wbr vz cc crab wcel wa
      cA cR vy cv wph cA cc wcel vy cv vz cv cabs cfv c1 clt wbr vz cc crab
      wcel rmanball.a adantr wph vy cv vz cv cabs cfv c1 clt wbr vz cc crab
      wcel wa cR wph cR crp wcel vy cv vz cv cabs cfv c1 clt wbr vz cc crab
      wcel rmanball.r adantr rpcnd wph vy cv vz cv cabs cfv c1 clt wbr vz cc
      crab wcel wa cR wph cR crp wcel vy cv vz cv cabs cfv c1 clt wbr vz cc
      crab wcel rmanball.r adantr rpne0d vy cv vz cv cabs cfv c1 clt wbr vz cc
      crab wcel vy cv cc wcel wph vy cv vz cv cabs cfv c1 clt wbr vz cc crab
      wcel vy cv cc wcel vy cv cabs cfv c1 clt wbr vz vy cv rmdkel simplbi
      adantl rmannormid mpteq2dva eqtrd vy vz cv cabs cfv c1 clt wbr vz cc
      crab mptresid eqtr4di $.
  $( Normalization is bijective and its converse is the explicit affine map.
    $)
  rmanbpair $p |- ( ph -> ( ( x e. ( A ( ball ` ( abs o. - ) ) R ) |-> ( ( x -
    A ) / R ) ) : ( A ( ball ` ( abs o. - ) ) R ) -1-1-onto-> { z e. CC | (
    abs ` z ) < 1 } /\ `' ( x e. ( A ( ball ` ( abs o. - ) ) R ) |-> ( ( x - A
    ) / R ) ) = ( y e. { z e. CC | ( abs ` z ) < 1 } |-> ( A + ( R x. y ) ) )
    ) ) $=
    wph cA cR cabs cmin ccom cbl cfv co vz cv cabs cfv c1 clt wbr vz cc crab
      vx cA cR cabs cmin ccom cbl cfv co vx cv cA cmin co cR cdiv co cmpt wf
      vz cv cabs cfv c1 clt wbr vz cc crab cA cR cabs cmin ccom cbl cfv co vy
      vz cv cabs cfv c1 clt wbr vz cc crab cA cR vy cv cmul co caddc co cmpt
      wf wa vx cA cR cabs cmin ccom cbl cfv co vx cv cA cmin co cR cdiv co
      cmpt vy vz cv cabs cfv c1 clt wbr vz cc crab cA cR vy cv cmul co caddc
      co cmpt ccom cid vz cv cabs cfv c1 clt wbr vz cc crab cres wceq vy vz cv
      cabs cfv c1 clt wbr vz cc crab cA cR vy cv cmul co caddc co cmpt vx cA
      cR cabs cmin ccom cbl cfv co vx cv cA cmin co cR cdiv co cmpt ccom cid
      cA cR cabs cmin ccom cbl cfv co cres wceq wa cA cR cabs cmin ccom cbl
      cfv co vz cv cabs cfv c1 clt wbr vz cc crab vx cA cR cabs cmin ccom cbl
      cfv co vx cv cA cmin co cR cdiv co cmpt wf1o vx cA cR cabs cmin ccom cbl
      cfv co vx cv cA cmin co cR cdiv co cmpt ccnv vy vz cv cabs cfv c1 clt
      wbr vz cc crab cA cR vy cv cmul co caddc co cmpt wceq wa wph cA cR cabs
      cmin ccom cbl cfv co vz cv cabs cfv c1 clt wbr vz cc crab vx cA cR cabs
      cmin ccom cbl cfv co vx cv cA cmin co cR cdiv co cmpt wf vz cv cabs cfv
      c1 clt wbr vz cc crab cA cR cabs cmin ccom cbl cfv co vy vz cv cabs cfv
      c1 clt wbr vz cc crab cA cR vy cv cmul co caddc co cmpt wf wph vx vz cA
      cR rmanball.a rmanball.r rmanbf wph vy vz cA cR rmanball.a rmanball.r
      rmanbg jca wph vx cA cR cabs cmin ccom cbl cfv co vx cv cA cmin co cR
      cdiv co cmpt vy vz cv cabs cfv c1 clt wbr vz cc crab cA cR vy cv cmul co
      caddc co cmpt ccom cid vz cv cabs cfv c1 clt wbr vz cc crab cres wceq vy
      vz cv cabs cfv c1 clt wbr vz cc crab cA cR vy cv cmul co caddc co cmpt
      vx cA cR cabs cmin ccom cbl cfv co vx cv cA cmin co cR cdiv co cmpt ccom
      cid cA cR cabs cmin ccom cbl cfv co cres wceq wph vx vy vz cA cR
      rmanball.a rmanball.r rmanbfg wph vx vy vz cA cR rmanball.a rmanball.r
      rmanbgf jca cA cR cabs cmin ccom cbl cfv co vz cv cabs cfv c1 clt wbr vz
      cc crab vx cA cR cabs cmin ccom cbl cfv co vx cv cA cmin co cR cdiv co
      cmpt vy vz cv cabs cfv c1 clt wbr vz cc crab cA cR vy cv cmul co caddc
      co cmpt fcof1o syl2anc $.
  $( Riemann mapping for every open complex ball of positive radius.  The
    given map is a bijection, holomorphic in both directions. $)
  rmanball $p |- ( ph -> ( ( x e. ( A ( ball ` ( abs o. - ) ) R ) |-> ( ( x -
    A ) / R ) ) : ( A ( ball ` ( abs o. - ) ) R ) -1-1-onto-> { z e. CC | (
    abs ` z ) < 1 } /\ ( A ( ball ` ( abs o. - ) ) R ) C_ dom ( CC _D ( x e. (
    A ( ball ` ( abs o. - ) ) R ) |-> ( ( x - A ) / R ) ) ) /\ { z e. CC | (
    abs ` z ) < 1 } C_ dom ( CC _D `' ( x e. ( A ( ball ` ( abs o. - ) ) R )
    |-> ( ( x - A ) / R ) ) ) ) ) $=
    wph cA cR cabs cmin ccom cbl cfv co vz cv cabs cfv c1 clt wbr vz cc crab
      vx cA cR cabs cmin ccom cbl cfv co vx cv cA cmin co cR cdiv co cmpt wf1o
      cA cR cabs cmin ccom cbl cfv co cc vx cA cR cabs cmin ccom cbl cfv co vx
      cv cA cmin co cR cdiv co cmpt cdv co cdm wss vz cv cabs cfv c1 clt wbr
      vz cc crab cc vx cA cR cabs cmin ccom cbl cfv co vx cv cA cmin co cR
      cdiv co cmpt ccnv cdv co cdm wss wph cA cR cabs cmin ccom cbl cfv co vz
      cv cabs cfv c1 clt wbr vz cc crab vx cA cR cabs cmin ccom cbl cfv co vx
      cv cA cmin co cR cdiv co cmpt wf1o vx cA cR cabs cmin ccom cbl cfv co vx
      cv cA cmin co cR cdiv co cmpt ccnv vy vz cv cabs cfv c1 clt wbr vz cc
      crab cA cR vy cv cmul co caddc co cmpt wceq wph vx vy vz cA cR
      rmanball.a rmanball.r rmanbpair simpld wph c1 cR cdiv co cA cR cabs cmin
      ccom cbl cfv co vx cA cR cabs cmin ccom cbl cfv co vx cv cA cmin co cR
      cdiv co cmpt wph vx cA cR cA cR cabs cmin ccom cbl cfv co wph cA cR
      rmanball.a rmanball.r rmanbop rmanball.a wph cR rmanball.r rpcnd wph cR
      rmanball.r rpne0d rmannormd wph cR wph cR rmanball.r rpcnd wph cR
      rmanball.r rpne0d reccld rmandvc wph vz cv cabs cfv c1 clt wbr vz cc
      crab cc vy vz cv cabs cfv c1 clt wbr vz cc crab cA cR vy cv cmul co
      caddc co cmpt cdv co cdm cc vx cA cR cabs cmin ccom cbl cfv co vx cv cA
      cmin co cR cdiv co cmpt ccnv cdv co cdm wph cR vz cv cabs cfv c1 clt wbr
      vz cc crab vy vz cv cabs cfv c1 clt wbr vz cc crab cA cR vy cv cmul co
      caddc co cmpt wph vy cA cR vz cv cabs cfv c1 clt wbr vz cc crab vz cv
      cabs cfv c1 clt wbr vz cc crab ccnfld ctopn cfv wcel wph vz rmdkop a1i
      rmanball.a wph cR rmanball.r rpcnd rmanlind wph cR rmanball.r rpcnd
      rmandvc wph cc vx cA cR cabs cmin ccom cbl cfv co vx cv cA cmin co cR
      cdiv co cmpt ccnv cdv co cc vy vz cv cabs cfv c1 clt wbr vz cc crab cA
      cR vy cv cmul co caddc co cmpt cdv co wph vx cA cR cabs cmin ccom cbl
      cfv co vx cv cA cmin co cR cdiv co cmpt ccnv vy vz cv cabs cfv c1 clt
      wbr vz cc crab cA cR vy cv cmul co caddc co cmpt cc cdv wph cA cR cabs
      cmin ccom cbl cfv co vz cv cabs cfv c1 clt wbr vz cc crab vx cA cR cabs
      cmin ccom cbl cfv co vx cv cA cmin co cR cdiv co cmpt wf1o vx cA cR cabs
      cmin ccom cbl cfv co vx cv cA cmin co cR cdiv co cmpt ccnv vy vz cv cabs
      cfv c1 clt wbr vz cc crab cA cR vy cv cmul co caddc co cmpt wceq wph vx
      vy vz cA cR rmanball.a rmanball.r rmanbpair simprd oveq2d dmeqd sseqtrrd
      3jca $.
  $( Normalization sends the center of the ball to zero. $)
  rmanbzero $p |- ( ph -> ( ( x e. ( A ( ball ` ( abs o. - ) ) R ) |-> ( ( x -
    A ) / R ) ) ` A ) = 0 ) $=
    wph cA vx cA cR cabs cmin ccom cbl cfv co vx cv cA cmin co cR cdiv co cmpt
      cfv cA cA cmin co cR cdiv co cc0 wph vx cA vx cv cA cmin co cR cdiv co
      cA cA cmin co cR cdiv co cA cR cabs cmin ccom cbl cfv co vx cA cR cabs
      cmin ccom cbl cfv co vx cv cA cmin co cR cdiv co cmpt cc vx cA cR cabs
      cmin ccom cbl cfv co vx cv cA cmin co cR cdiv co cmpt eqid vx cv cA wceq
      vx cv cA cmin co cA cA cmin co cR cdiv vx cv cA cA cmin oveq1 oveq1d wph
      cA cR rmanball.a rmanball.r rmanbctr wph cA cA cmin co cR cdiv co cc0 cc
      wph cA cA cmin co cR cdiv co cc0 cR cdiv co cc0 wph cA cA cmin co cc0 cR
      cdiv wph cA rmanball.a subidd oveq1d wph cR wph cR rmanball.r rpcnd wph
      cR rmanball.r rpne0d div0d eqtrd wph 0cnd eqeltrd fvmptd3 wph cA cA cmin
      co cR cdiv co cc0 cR cdiv co cc0 wph cA cA cmin co cc0 cR cdiv wph cA
      rmanball.a subidd oveq1d wph cR wph cR rmanball.r rpcnd wph cR
      rmanball.r rpne0d div0d eqtrd eqtrd $.
  $( The derivative at the center is the reciprocal radius. $)
  rmanbdv $p |- ( ph -> ( ( CC _D ( x e. ( A ( ball ` ( abs o. - ) ) R ) |-> (
    ( x - A ) / R ) ) ) ` A ) = ( 1 / R ) ) $=
    wph c1 cR cdiv co cA cR cabs cmin ccom cbl cfv co vx cA cR cabs cmin ccom
      cbl cfv co vx cv cA cmin co cR cdiv co cmpt cA wph vx cA cR cA cR cabs
      cmin ccom cbl cfv co wph cA cR rmanball.a rmanball.r rmanbop rmanball.a
      wph cR rmanball.r rpcnd wph cR rmanball.r rpne0d rmannormd wph cR wph cR
      rmanball.r rpcnd wph cR rmanball.r rpne0d reccld wph cA cR rmanball.a
      rmanball.r rmanbctr rmandvcv $.
  $( The center derivative is positive real, as required by the standard
    normalization. $)
  rmanbpos $p |- ( ph -> ( ( CC _D ( x e. ( A ( ball ` ( abs o. - ) ) R ) |->
    ( ( x - A ) / R ) ) ) ` A ) e. RR+ ) $=
    wph cA cc vx cA cR cabs cmin ccom cbl cfv co vx cv cA cmin co cR cdiv co
      cmpt cdv co cfv c1 cR cdiv co crp wph vx cA cR rmanball.a rmanball.r
      rmanbdv wph cR crp wcel c1 cR cdiv co crp wcel rmanball.r cR rpreccl syl
      eqeltrd $.
$}
