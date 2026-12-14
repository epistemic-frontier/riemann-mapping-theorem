${
  rmmbpun.1 $e |- ( ph -> C e. CC ) $.
  $( The complement of a point is open in the complex plane. $)
  rmmbpun $p |- ( ph -> ( CC \ { C } ) e. ( TopOpen ` CCfld ) ) $=
    wph cC csn ccnfld ctopn cfv ccld cfv wcel cc cC csn cdif ccnfld ctopn cfv
      wcel wph ccnfld ctopn cfv ct1 wcel cC cc wcel cC csn ccnfld ctopn cfv
      ccld cfv wcel ccnfld ctopn cfv cha wcel ccnfld ctopn cfv ct1 wcel ccnfld
      ctopn cfv ccnfld ctopn cfv eqid cnfldhaus ccnfld ctopn cfv haust1 ax-mp
      rmmbpun.1 cC ccnfld ctopn cfv cc unicntop t1sncld sylancr cC csn ccnfld
      ctopn cfv cc unicntop cldopn syl $.
$}

${
  $d x ph $.
  $d x C $.
  $d x L $.
  $d y ph $.
  $d y C $.
  $d y L $.
  $d x y $.
  rmmbkr.1 $e |- ( ph -> C e. CC ) $.
  rmmbkr.2 $e |- ( ph -> L e. CC ) $.
  rmmbkr.3 $e |- ( ph -> L =/= 0 ) $.
  $( The scaled reciprocal maps the plane punctured at C into the punctured
    plane. $)
  rmmbkf $p |- ( ph -> ( x e. ( CC \ { C } ) |-> ( L / ( x - C ) ) ) : ( CC \
    { C } ) --> ( CC \ { 0 } ) ) $=
    wph vx cc cC csn cdif cL vx cv cC cmin co cdiv co cc cc0 csn cdif wph vx
      cv cc cC csn cdif wcel wa cL vx cv cC cmin co cdiv co cc cc0 wph vx cv
      cc cC csn cdif wcel wa cL vx cv cC cmin co wph cL cc wcel vx cv cc cC
      csn cdif wcel rmmbkr.2 adantr wph vx cv cc cC csn cdif wcel wa vx cv cC
      wph vx cv cc cC csn cdif wcel wa vx cv cc wcel vx cv cC wne wph vx cv cc
      cC csn cdif wcel wa vx cv cc cC csn cdif wcel vx cv cc wcel vx cv cC wne
      wa wph vx cv cc cC csn cdif wcel simpr vx cv cc cC eldifsn sylib simpld
      wph cC cc wcel vx cv cc cC csn cdif wcel rmmbkr.1 adantr subcld wph vx
      cv cc cC csn cdif wcel wa vx cv cC wph vx cv cc cC csn cdif wcel wa vx
      cv cc wcel vx cv cC wne wph vx cv cc cC csn cdif wcel wa vx cv cc cC csn
      cdif wcel vx cv cc wcel vx cv cC wne wa wph vx cv cc cC csn cdif wcel
      simpr vx cv cc cC eldifsn sylib simpld wph cC cc wcel vx cv cc cC csn
      cdif wcel rmmbkr.1 adantr wph vx cv cc cC csn cdif wcel wa vx cv cc wcel
      vx cv cC wne wph vx cv cc cC csn cdif wcel wa vx cv cc cC csn cdif wcel
      vx cv cc wcel vx cv cC wne wa wph vx cv cc cC csn cdif wcel simpr vx cv
      cc cC eldifsn sylib simprd subne0d divcld wph vx cv cc cC csn cdif wcel
      wa cL vx cv cC cmin co wph cL cc wcel vx cv cc cC csn cdif wcel rmmbkr.2
      adantr wph vx cv cc cC csn cdif wcel wa vx cv cC wph vx cv cc cC csn
      cdif wcel wa vx cv cc wcel vx cv cC wne wph vx cv cc cC csn cdif wcel wa
      vx cv cc cC csn cdif wcel vx cv cc wcel vx cv cC wne wa wph vx cv cc cC
      csn cdif wcel simpr vx cv cc cC eldifsn sylib simpld wph cC cc wcel vx
      cv cc cC csn cdif wcel rmmbkr.1 adantr subcld wph cL cc0 wne vx cv cc cC
      csn cdif wcel rmmbkr.3 adantr wph vx cv cc cC csn cdif wcel wa vx cv cC
      wph vx cv cc cC csn cdif wcel wa vx cv cc wcel vx cv cC wne wph vx cv cc
      cC csn cdif wcel wa vx cv cc cC csn cdif wcel vx cv cc wcel vx cv cC wne
      wa wph vx cv cc cC csn cdif wcel simpr vx cv cc cC eldifsn sylib simpld
      wph cC cc wcel vx cv cc cC csn cdif wcel rmmbkr.1 adantr wph vx cv cc cC
      csn cdif wcel wa vx cv cc wcel vx cv cC wne wph vx cv cc cC csn cdif
      wcel wa vx cv cc cC csn cdif wcel vx cv cc wcel vx cv cC wne wa wph vx
      cv cc cC csn cdif wcel simpr vx cv cc cC eldifsn sylib simprd subne0d
      divne0d eldifsnd fmpttd $.
  $( Adding C back after reciprocal scaling gives the reverse map. $)
  rmmbjf $p |- ( ph -> ( y e. ( CC \ { 0 } ) |-> ( C + ( L / y ) ) ) : ( CC \
    { 0 } ) --> ( CC \ { C } ) ) $=
    wph vy cc cc0 csn cdif cC cL vy cv cdiv co caddc co cc cC csn cdif wph vy
      cv cc cc0 csn cdif wcel wa cC cL vy cv cdiv co caddc co cc cC wph vy cv
      cc cc0 csn cdif wcel wa cC cL vy cv cdiv co wph cC cc wcel vy cv cc cc0
      csn cdif wcel rmmbkr.1 adantr wph vy cv cc cc0 csn cdif wcel wa cL vy cv
      wph cL cc wcel vy cv cc cc0 csn cdif wcel rmmbkr.2 adantr wph vy cv cc
      cc0 csn cdif wcel wa vy cv cc wcel vy cv cc0 wne wph vy cv cc cc0 csn
      cdif wcel wa vy cv cc cc0 csn cdif wcel vy cv cc wcel vy cv cc0 wne wa
      wph vy cv cc cc0 csn cdif wcel simpr vy cv cc cc0 eldifsn sylib simpld
      wph vy cv cc cc0 csn cdif wcel wa vy cv cc wcel vy cv cc0 wne wph vy cv
      cc cc0 csn cdif wcel wa vy cv cc cc0 csn cdif wcel vy cv cc wcel vy cv
      cc0 wne wa wph vy cv cc cc0 csn cdif wcel simpr vy cv cc cc0 eldifsn
      sylib simprd divcld addcld wph vy cv cc cc0 csn cdif wcel wa cC cL vy cv
      cdiv co caddc co cC wph vy cv cc cc0 csn cdif wcel wa cC cL vy cv cdiv
      co wph cC cc wcel vy cv cc cc0 csn cdif wcel rmmbkr.1 adantr wph vy cv
      cc cc0 csn cdif wcel wa cL vy cv wph cL cc wcel vy cv cc cc0 csn cdif
      wcel rmmbkr.2 adantr wph vy cv cc cc0 csn cdif wcel wa vy cv cc wcel vy
      cv cc0 wne wph vy cv cc cc0 csn cdif wcel wa vy cv cc cc0 csn cdif wcel
      vy cv cc wcel vy cv cc0 wne wa wph vy cv cc cc0 csn cdif wcel simpr vy
      cv cc cc0 eldifsn sylib simpld wph vy cv cc cc0 csn cdif wcel wa vy cv
      cc wcel vy cv cc0 wne wph vy cv cc cc0 csn cdif wcel wa vy cv cc cc0 csn
      cdif wcel vy cv cc wcel vy cv cc0 wne wa wph vy cv cc cc0 csn cdif wcel
      simpr vy cv cc cc0 eldifsn sylib simprd divcld addcld wph cC cc wcel vy
      cv cc cc0 csn cdif wcel rmmbkr.1 adantr wph vy cv cc cc0 csn cdif wcel
      wa cC cL vy cv cdiv co caddc co cC cmin co cL vy cv cdiv co cc0 wph vy
      cv cc cc0 csn cdif wcel wa cC cL vy cv cdiv co wph cC cc wcel vy cv cc
      cc0 csn cdif wcel rmmbkr.1 adantr wph vy cv cc cc0 csn cdif wcel wa cL
      vy cv wph cL cc wcel vy cv cc cc0 csn cdif wcel rmmbkr.2 adantr wph vy
      cv cc cc0 csn cdif wcel wa vy cv cc wcel vy cv cc0 wne wph vy cv cc cc0
      csn cdif wcel wa vy cv cc cc0 csn cdif wcel vy cv cc wcel vy cv cc0 wne
      wa wph vy cv cc cc0 csn cdif wcel simpr vy cv cc cc0 eldifsn sylib
      simpld wph vy cv cc cc0 csn cdif wcel wa vy cv cc wcel vy cv cc0 wne wph
      vy cv cc cc0 csn cdif wcel wa vy cv cc cc0 csn cdif wcel vy cv cc wcel
      vy cv cc0 wne wa wph vy cv cc cc0 csn cdif wcel simpr vy cv cc cc0
      eldifsn sylib simprd divcld pncan2d wph vy cv cc cc0 csn cdif wcel wa cL
      vy cv wph cL cc wcel vy cv cc cc0 csn cdif wcel rmmbkr.2 adantr wph vy
      cv cc cc0 csn cdif wcel wa vy cv cc wcel vy cv cc0 wne wph vy cv cc cc0
      csn cdif wcel wa vy cv cc cc0 csn cdif wcel vy cv cc wcel vy cv cc0 wne
      wa wph vy cv cc cc0 csn cdif wcel simpr vy cv cc cc0 eldifsn sylib
      simpld wph cL cc0 wne vy cv cc cc0 csn cdif wcel rmmbkr.3 adantr wph vy
      cv cc cc0 csn cdif wcel wa vy cv cc wcel vy cv cc0 wne wph vy cv cc cc0
      csn cdif wcel wa vy cv cc cc0 csn cdif wcel vy cv cc wcel vy cv cc0 wne
      wa wph vy cv cc cc0 csn cdif wcel simpr vy cv cc cc0 eldifsn sylib
      simprd divne0d eqnetrd subne0ad eldifsnd fmpttd $.
  $( The reverse map is a left inverse. $)
  rmmbjk $p |- ( ph -> ( ( y e. ( CC \ { 0 } ) |-> ( C + ( L / y ) ) ) o. ( x
    e. ( CC \ { C } ) |-> ( L / ( x - C ) ) ) ) = ( _I |` ( CC \ { C } ) ) )
    $=
    wph vy cc cc0 csn cdif cC cL vy cv cdiv co caddc co cmpt vx cc cC csn cdif
      cL vx cv cC cmin co cdiv co cmpt ccom vx cc cC csn cdif vx cv cmpt cid
      cc cC csn cdif cres wph vy cc cc0 csn cdif cC cL vy cv cdiv co caddc co
      cmpt vx cc cC csn cdif cL vx cv cC cmin co cdiv co cmpt ccom vx cc cC
      csn cdif cC cL cL vx cv cC cmin co cdiv co cdiv co caddc co cmpt vx cc
      cC csn cdif vx cv cmpt wph vx vy cc cC csn cdif cc cc0 csn cdif cL vx cv
      cC cmin co cdiv co cC cL vy cv cdiv co caddc co cC cL cL vx cv cC cmin
      co cdiv co cdiv co caddc co vx cc cC csn cdif cL vx cv cC cmin co cdiv
      co cmpt vy cc cc0 csn cdif cC cL vy cv cdiv co caddc co cmpt wph vx cv
      cc cC csn cdif wcel wa cL vx cv cC cmin co cdiv co cc cc0 wph vx cv cc
      cC csn cdif wcel wa cL vx cv cC cmin co wph cL cc wcel vx cv cc cC csn
      cdif wcel rmmbkr.2 adantr wph vx cv cc cC csn cdif wcel wa vx cv cC wph
      vx cv cc cC csn cdif wcel wa vx cv cc wcel vx cv cC wne wph vx cv cc cC
      csn cdif wcel wa vx cv cc cC csn cdif wcel vx cv cc wcel vx cv cC wne wa
      wph vx cv cc cC csn cdif wcel simpr vx cv cc cC eldifsn sylib simpld wph
      cC cc wcel vx cv cc cC csn cdif wcel rmmbkr.1 adantr subcld wph vx cv cc
      cC csn cdif wcel wa vx cv cC wph vx cv cc cC csn cdif wcel wa vx cv cc
      wcel vx cv cC wne wph vx cv cc cC csn cdif wcel wa vx cv cc cC csn cdif
      wcel vx cv cc wcel vx cv cC wne wa wph vx cv cc cC csn cdif wcel simpr
      vx cv cc cC eldifsn sylib simpld wph cC cc wcel vx cv cc cC csn cdif
      wcel rmmbkr.1 adantr wph vx cv cc cC csn cdif wcel wa vx cv cc wcel vx
      cv cC wne wph vx cv cc cC csn cdif wcel wa vx cv cc cC csn cdif wcel vx
      cv cc wcel vx cv cC wne wa wph vx cv cc cC csn cdif wcel simpr vx cv cc
      cC eldifsn sylib simprd subne0d divcld wph vx cv cc cC csn cdif wcel wa
      cL vx cv cC cmin co wph cL cc wcel vx cv cc cC csn cdif wcel rmmbkr.2
      adantr wph vx cv cc cC csn cdif wcel wa vx cv cC wph vx cv cc cC csn
      cdif wcel wa vx cv cc wcel vx cv cC wne wph vx cv cc cC csn cdif wcel wa
      vx cv cc cC csn cdif wcel vx cv cc wcel vx cv cC wne wa wph vx cv cc cC
      csn cdif wcel simpr vx cv cc cC eldifsn sylib simpld wph cC cc wcel vx
      cv cc cC csn cdif wcel rmmbkr.1 adantr subcld wph cL cc0 wne vx cv cc cC
      csn cdif wcel rmmbkr.3 adantr wph vx cv cc cC csn cdif wcel wa vx cv cC
      wph vx cv cc cC csn cdif wcel wa vx cv cc wcel vx cv cC wne wph vx cv cc
      cC csn cdif wcel wa vx cv cc cC csn cdif wcel vx cv cc wcel vx cv cC wne
      wa wph vx cv cc cC csn cdif wcel simpr vx cv cc cC eldifsn sylib simpld
      wph cC cc wcel vx cv cc cC csn cdif wcel rmmbkr.1 adantr wph vx cv cc cC
      csn cdif wcel wa vx cv cc wcel vx cv cC wne wph vx cv cc cC csn cdif
      wcel wa vx cv cc cC csn cdif wcel vx cv cc wcel vx cv cC wne wa wph vx
      cv cc cC csn cdif wcel simpr vx cv cc cC eldifsn sylib simprd subne0d
      divne0d eldifsnd wph vx cc cC csn cdif cL vx cv cC cmin co cdiv co cmpt
      eqidd wph vy cc cc0 csn cdif cC cL vy cv cdiv co caddc co cmpt eqidd vy
      cv cL vx cv cC cmin co cdiv co wceq cL vy cv cdiv co cL cL vx cv cC cmin
      co cdiv co cdiv co cC caddc vy cv cL vx cv cC cmin co cdiv co cL cdiv
      oveq2 oveq2d fmptco wph vx cc cC csn cdif cC cL cL vx cv cC cmin co cdiv
      co cdiv co caddc co vx cv wph vx cv cc cC csn cdif wcel wa cC cL cL vx
      cv cC cmin co cdiv co cdiv co caddc co cC vx cv cC cmin co caddc co vx
      cv wph vx cv cc cC csn cdif wcel wa cL cL vx cv cC cmin co cdiv co cdiv
      co vx cv cC cmin co cC caddc wph vx cv cc cC csn cdif wcel wa cL vx cv
      cC cmin co wph cL cc wcel vx cv cc cC csn cdif wcel rmmbkr.2 adantr wph
      vx cv cc cC csn cdif wcel wa vx cv cC wph vx cv cc cC csn cdif wcel wa
      vx cv cc wcel vx cv cC wne wph vx cv cc cC csn cdif wcel wa vx cv cc cC
      csn cdif wcel vx cv cc wcel vx cv cC wne wa wph vx cv cc cC csn cdif
      wcel simpr vx cv cc cC eldifsn sylib simpld wph cC cc wcel vx cv cc cC
      csn cdif wcel rmmbkr.1 adantr subcld wph cL cc0 wne vx cv cc cC csn cdif
      wcel rmmbkr.3 adantr wph vx cv cc cC csn cdif wcel wa vx cv cC wph vx cv
      cc cC csn cdif wcel wa vx cv cc wcel vx cv cC wne wph vx cv cc cC csn
      cdif wcel wa vx cv cc cC csn cdif wcel vx cv cc wcel vx cv cC wne wa wph
      vx cv cc cC csn cdif wcel simpr vx cv cc cC eldifsn sylib simpld wph cC
      cc wcel vx cv cc cC csn cdif wcel rmmbkr.1 adantr wph vx cv cc cC csn
      cdif wcel wa vx cv cc wcel vx cv cC wne wph vx cv cc cC csn cdif wcel wa
      vx cv cc cC csn cdif wcel vx cv cc wcel vx cv cC wne wa wph vx cv cc cC
      csn cdif wcel simpr vx cv cc cC eldifsn sylib simprd subne0d ddcand
      oveq2d wph vx cv cc cC csn cdif wcel wa cC vx cv wph cC cc wcel vx cv cc
      cC csn cdif wcel rmmbkr.1 adantr wph vx cv cc cC csn cdif wcel wa vx cv
      cc wcel vx cv cC wne wph vx cv cc cC csn cdif wcel wa vx cv cc cC csn
      cdif wcel vx cv cc wcel vx cv cC wne wa wph vx cv cc cC csn cdif wcel
      simpr vx cv cc cC eldifsn sylib simpld pncan3d eqtrd mpteq2dva eqtrd vx
      cc cC csn cdif mptresid eqtr4di $.
  $( The reverse map is a right inverse. $)
  rmmbkj $p |- ( ph -> ( ( x e. ( CC \ { C } ) |-> ( L / ( x - C ) ) ) o. ( y
    e. ( CC \ { 0 } ) |-> ( C + ( L / y ) ) ) ) = ( _I |` ( CC \ { 0 } ) ) )
    $=
    wph vx cc cC csn cdif cL vx cv cC cmin co cdiv co cmpt vy cc cc0 csn cdif
      cC cL vy cv cdiv co caddc co cmpt ccom vy cc cc0 csn cdif vy cv cmpt cid
      cc cc0 csn cdif cres wph vx cc cC csn cdif cL vx cv cC cmin co cdiv co
      cmpt vy cc cc0 csn cdif cC cL vy cv cdiv co caddc co cmpt ccom vy cc cc0
      csn cdif cL cC cL vy cv cdiv co caddc co cC cmin co cdiv co cmpt vy cc
      cc0 csn cdif vy cv cmpt wph vy vx cc cc0 csn cdif cc cC csn cdif cC cL
      vy cv cdiv co caddc co cL vx cv cC cmin co cdiv co cL cC cL vy cv cdiv
      co caddc co cC cmin co cdiv co vy cc cc0 csn cdif cC cL vy cv cdiv co
      caddc co cmpt vx cc cC csn cdif cL vx cv cC cmin co cdiv co cmpt wph vy
      cv cc cc0 csn cdif wcel wa cC cL vy cv cdiv co caddc co cc cC wph vy cv
      cc cc0 csn cdif wcel wa cC cL vy cv cdiv co wph cC cc wcel vy cv cc cc0
      csn cdif wcel rmmbkr.1 adantr wph vy cv cc cc0 csn cdif wcel wa cL vy cv
      wph cL cc wcel vy cv cc cc0 csn cdif wcel rmmbkr.2 adantr wph vy cv cc
      cc0 csn cdif wcel wa vy cv cc wcel vy cv cc0 wne wph vy cv cc cc0 csn
      cdif wcel wa vy cv cc cc0 csn cdif wcel vy cv cc wcel vy cv cc0 wne wa
      wph vy cv cc cc0 csn cdif wcel simpr vy cv cc cc0 eldifsn sylib simpld
      wph vy cv cc cc0 csn cdif wcel wa vy cv cc wcel vy cv cc0 wne wph vy cv
      cc cc0 csn cdif wcel wa vy cv cc cc0 csn cdif wcel vy cv cc wcel vy cv
      cc0 wne wa wph vy cv cc cc0 csn cdif wcel simpr vy cv cc cc0 eldifsn
      sylib simprd divcld addcld wph vy cv cc cc0 csn cdif wcel wa cC cL vy cv
      cdiv co caddc co cC wph vy cv cc cc0 csn cdif wcel wa cC cL vy cv cdiv
      co wph cC cc wcel vy cv cc cc0 csn cdif wcel rmmbkr.1 adantr wph vy cv
      cc cc0 csn cdif wcel wa cL vy cv wph cL cc wcel vy cv cc cc0 csn cdif
      wcel rmmbkr.2 adantr wph vy cv cc cc0 csn cdif wcel wa vy cv cc wcel vy
      cv cc0 wne wph vy cv cc cc0 csn cdif wcel wa vy cv cc cc0 csn cdif wcel
      vy cv cc wcel vy cv cc0 wne wa wph vy cv cc cc0 csn cdif wcel simpr vy
      cv cc cc0 eldifsn sylib simpld wph vy cv cc cc0 csn cdif wcel wa vy cv
      cc wcel vy cv cc0 wne wph vy cv cc cc0 csn cdif wcel wa vy cv cc cc0 csn
      cdif wcel vy cv cc wcel vy cv cc0 wne wa wph vy cv cc cc0 csn cdif wcel
      simpr vy cv cc cc0 eldifsn sylib simprd divcld addcld wph cC cc wcel vy
      cv cc cc0 csn cdif wcel rmmbkr.1 adantr wph vy cv cc cc0 csn cdif wcel
      wa cC cL vy cv cdiv co caddc co cC cmin co cL vy cv cdiv co cc0 wph vy
      cv cc cc0 csn cdif wcel wa cC cL vy cv cdiv co wph cC cc wcel vy cv cc
      cc0 csn cdif wcel rmmbkr.1 adantr wph vy cv cc cc0 csn cdif wcel wa cL
      vy cv wph cL cc wcel vy cv cc cc0 csn cdif wcel rmmbkr.2 adantr wph vy
      cv cc cc0 csn cdif wcel wa vy cv cc wcel vy cv cc0 wne wph vy cv cc cc0
      csn cdif wcel wa vy cv cc cc0 csn cdif wcel vy cv cc wcel vy cv cc0 wne
      wa wph vy cv cc cc0 csn cdif wcel simpr vy cv cc cc0 eldifsn sylib
      simpld wph vy cv cc cc0 csn cdif wcel wa vy cv cc wcel vy cv cc0 wne wph
      vy cv cc cc0 csn cdif wcel wa vy cv cc cc0 csn cdif wcel vy cv cc wcel
      vy cv cc0 wne wa wph vy cv cc cc0 csn cdif wcel simpr vy cv cc cc0
      eldifsn sylib simprd divcld pncan2d wph vy cv cc cc0 csn cdif wcel wa cL
      vy cv wph cL cc wcel vy cv cc cc0 csn cdif wcel rmmbkr.2 adantr wph vy
      cv cc cc0 csn cdif wcel wa vy cv cc wcel vy cv cc0 wne wph vy cv cc cc0
      csn cdif wcel wa vy cv cc cc0 csn cdif wcel vy cv cc wcel vy cv cc0 wne
      wa wph vy cv cc cc0 csn cdif wcel simpr vy cv cc cc0 eldifsn sylib
      simpld wph cL cc0 wne vy cv cc cc0 csn cdif wcel rmmbkr.3 adantr wph vy
      cv cc cc0 csn cdif wcel wa vy cv cc wcel vy cv cc0 wne wph vy cv cc cc0
      csn cdif wcel wa vy cv cc cc0 csn cdif wcel vy cv cc wcel vy cv cc0 wne
      wa wph vy cv cc cc0 csn cdif wcel simpr vy cv cc cc0 eldifsn sylib
      simprd divne0d eqnetrd subne0ad eldifsnd wph vy cc cc0 csn cdif cC cL vy
      cv cdiv co caddc co cmpt eqidd wph vx cc cC csn cdif cL vx cv cC cmin co
      cdiv co cmpt eqidd vx cv cC cL vy cv cdiv co caddc co wceq vx cv cC cmin
      co cC cL vy cv cdiv co caddc co cC cmin co cL cdiv vx cv cC cL vy cv
      cdiv co caddc co cC cmin oveq1 oveq2d fmptco wph vy cc cc0 csn cdif cL
      cC cL vy cv cdiv co caddc co cC cmin co cdiv co vy cv wph vy cv cc cc0
      csn cdif wcel wa cL cC cL vy cv cdiv co caddc co cC cmin co cdiv co cL
      cL vy cv cdiv co cdiv co vy cv wph vy cv cc cc0 csn cdif wcel wa cC cL
      vy cv cdiv co caddc co cC cmin co cL vy cv cdiv co cL cdiv wph vy cv cc
      cc0 csn cdif wcel wa cC cL vy cv cdiv co wph cC cc wcel vy cv cc cc0 csn
      cdif wcel rmmbkr.1 adantr wph vy cv cc cc0 csn cdif wcel wa cL vy cv wph
      cL cc wcel vy cv cc cc0 csn cdif wcel rmmbkr.2 adantr wph vy cv cc cc0
      csn cdif wcel wa vy cv cc wcel vy cv cc0 wne wph vy cv cc cc0 csn cdif
      wcel wa vy cv cc cc0 csn cdif wcel vy cv cc wcel vy cv cc0 wne wa wph vy
      cv cc cc0 csn cdif wcel simpr vy cv cc cc0 eldifsn sylib simpld wph vy
      cv cc cc0 csn cdif wcel wa vy cv cc wcel vy cv cc0 wne wph vy cv cc cc0
      csn cdif wcel wa vy cv cc cc0 csn cdif wcel vy cv cc wcel vy cv cc0 wne
      wa wph vy cv cc cc0 csn cdif wcel simpr vy cv cc cc0 eldifsn sylib
      simprd divcld pncan2d oveq2d wph vy cv cc cc0 csn cdif wcel wa cL vy cv
      wph cL cc wcel vy cv cc cc0 csn cdif wcel rmmbkr.2 adantr wph vy cv cc
      cc0 csn cdif wcel wa vy cv cc wcel vy cv cc0 wne wph vy cv cc cc0 csn
      cdif wcel wa vy cv cc cc0 csn cdif wcel vy cv cc wcel vy cv cc0 wne wa
      wph vy cv cc cc0 csn cdif wcel simpr vy cv cc cc0 eldifsn sylib simpld
      wph cL cc0 wne vy cv cc cc0 csn cdif wcel rmmbkr.3 adantr wph vy cv cc
      cc0 csn cdif wcel wa vy cv cc wcel vy cv cc0 wne wph vy cv cc cc0 csn
      cdif wcel wa vy cv cc cc0 csn cdif wcel vy cv cc wcel vy cv cc0 wne wa
      wph vy cv cc cc0 csn cdif wcel simpr vy cv cc cc0 eldifsn sylib simprd
      ddcand eqtrd mpteq2dva eqtrd vy cc cc0 csn cdif mptresid eqtr4di $.
  $( The quotient rule makes the scaled reciprocal holomorphic away from C. $)
  rmmbkh $p |- ( ph -> ( CC \ { C } ) C_ dom ( CC _D ( x e. ( CC \ { C } ) |->
    ( L / ( x - C ) ) ) ) ) $=
    wph cc cC csn cdif cc cC csn cdif cc vx cc cC csn cdif cL vx cv cC cmin co
      cdiv co cmpt cdv co cdm cc cC csn cdif ssid wph cc vx cc cC csn cdif cL
      vx cv cC cmin co cdiv co cmpt cdv co cdm vx cc cC csn cdif cc0 vx cv cC
      cmin co cmul co c1 cc0 cmin co cL cmul co cmin co vx cv cC cmin co c2
      cexp co cdiv co cmpt cdm cc cC csn cdif wph cc vx cc cC csn cdif cL vx
      cv cC cmin co cdiv co cmpt cdv co vx cc cC csn cdif cc0 vx cv cC cmin co
      cmul co c1 cc0 cmin co cL cmul co cmin co vx cv cC cmin co c2 cexp co
      cdiv co cmpt wph vx cL cc0 vx cv cC cmin co c1 cc0 cmin co cc cc cc cC
      csn cdif cc cr cc cpr wcel wph cnelprrecn a1i wph cL cc wcel vx cv cc cC
      csn cdif wcel rmmbkr.2 adantr wph vx cv cc cC csn cdif wcel wa 0cnd wph
      vx cc cC csn cdif cL cc cc cr cc cpr wcel wph cnelprrecn a1i wph cc cC
      csn cdif ccnfld ctopn cfv ccnfld ctopn cfv cc crest co wph cC rmmbkr.1
      rmmbpun ccnfld ctopn cfv ctop wcel ccnfld ctopn cfv cc crest co ccnfld
      ctopn cfv wceq ccnfld ctopn cfv ccnfld ctopn cfv eqid cnfldtop ccnfld
      ctopn cfv ctop cc unicntop restid ax-mp eleqtrrdi rmmbkr.2 dvmptconst
      wph vx cv cc cC csn cdif wcel wa vx cv cC cmin co cc cc0 wph vx cv cc cC
      csn cdif wcel wa vx cv cC wph vx cv cc cC csn cdif wcel wa vx cv cc wcel
      vx cv cC wne wph vx cv cc cC csn cdif wcel wa vx cv cc cC csn cdif wcel
      vx cv cc wcel vx cv cC wne wa wph vx cv cc cC csn cdif wcel simpr vx cv
      cc cC eldifsn sylib simpld wph cC cc wcel vx cv cc cC csn cdif wcel
      rmmbkr.1 adantr subcld wph vx cv cc cC csn cdif wcel wa vx cv cC wph vx
      cv cc cC csn cdif wcel wa vx cv cc wcel vx cv cC wne wph vx cv cc cC csn
      cdif wcel wa vx cv cc cC csn cdif wcel vx cv cc wcel vx cv cC wne wa wph
      vx cv cc cC csn cdif wcel simpr vx cv cc cC eldifsn sylib simpld wph cC
      cc wcel vx cv cc cC csn cdif wcel rmmbkr.1 adantr wph vx cv cc cC csn
      cdif wcel wa vx cv cc wcel vx cv cC wne wph vx cv cc cC csn cdif wcel wa
      vx cv cc cC csn cdif wcel vx cv cc wcel vx cv cC wne wa wph vx cv cc cC
      csn cdif wcel simpr vx cv cc cC eldifsn sylib simprd subne0d eldifsnd
      wph vx cv cc cC csn cdif wcel wa c1 cc0 wph vx cv cc cC csn cdif wcel wa
      1cnd wph vx cv cc cC csn cdif wcel wa 0cnd subcld wph vx vx cv c1 cC cc0
      cc cc cc cc cC csn cdif cc cr cc cpr wcel wph cnelprrecn a1i wph vx cv
      cc cC csn cdif wcel wa vx cv cc wcel vx cv cC wne wph vx cv cc cC csn
      cdif wcel wa vx cv cc cC csn cdif wcel vx cv cc wcel vx cv cC wne wa wph
      vx cv cc cC csn cdif wcel simpr vx cv cc cC eldifsn sylib simpld wph vx
      cv cc cC csn cdif wcel wa 1cnd wph vx cc cC csn cdif cc cc cr cc cpr
      wcel wph cnelprrecn a1i wph cc cC csn cdif ccnfld ctopn cfv ccnfld ctopn
      cfv cc crest co wph cC rmmbkr.1 rmmbpun ccnfld ctopn cfv ctop wcel
      ccnfld ctopn cfv cc crest co ccnfld ctopn cfv wceq ccnfld ctopn cfv
      ccnfld ctopn cfv eqid cnfldtop ccnfld ctopn cfv ctop cc unicntop restid
      ax-mp eleqtrrdi dvmptidg wph cC cc wcel vx cv cc cC csn cdif wcel
      rmmbkr.1 adantr wph vx cv cc cC csn cdif wcel wa 0cnd wph vx cc cC csn
      cdif cC cc cc cr cc cpr wcel wph cnelprrecn a1i wph cc cC csn cdif
      ccnfld ctopn cfv ccnfld ctopn cfv cc crest co wph cC rmmbkr.1 rmmbpun
      ccnfld ctopn cfv ctop wcel ccnfld ctopn cfv cc crest co ccnfld ctopn cfv
      wceq ccnfld ctopn cfv ccnfld ctopn cfv eqid cnfldtop ccnfld ctopn cfv
      ctop cc unicntop restid ax-mp eleqtrrdi rmmbkr.1 dvmptconst dvmptsub
      dvmptdiv dmeqd wph vx vx cc cC csn cdif cc0 vx cv cC cmin co cmul co c1
      cc0 cmin co cL cmul co cmin co vx cv cC cmin co c2 cexp co cdiv co cmpt
      cc cC csn cdif cc0 vx cv cC cmin co cmul co c1 cc0 cmin co cL cmul co
      cmin co vx cv cC cmin co c2 cexp co cdiv co cc vx cc cC csn cdif cc0 vx
      cv cC cmin co cmul co c1 cc0 cmin co cL cmul co cmin co vx cv cC cmin co
      c2 cexp co cdiv co cmpt eqid wph vx cv cc cC csn cdif wcel wa cc0 vx cv
      cC cmin co cmul co c1 cc0 cmin co cL cmul co cmin co vx cv cC cmin co c2
      cexp co wph vx cv cc cC csn cdif wcel wa cc0 vx cv cC cmin co cmul co c1
      cc0 cmin co cL cmul co wph vx cv cc cC csn cdif wcel wa cc0 vx cv cC
      cmin co wph vx cv cc cC csn cdif wcel wa 0cnd wph vx cv cc cC csn cdif
      wcel wa vx cv cC wph vx cv cc cC csn cdif wcel wa vx cv cc wcel vx cv cC
      wne wph vx cv cc cC csn cdif wcel wa vx cv cc cC csn cdif wcel vx cv cc
      wcel vx cv cC wne wa wph vx cv cc cC csn cdif wcel simpr vx cv cc cC
      eldifsn sylib simpld wph cC cc wcel vx cv cc cC csn cdif wcel rmmbkr.1
      adantr subcld mulcld wph vx cv cc cC csn cdif wcel wa c1 cc0 cmin co cL
      wph vx cv cc cC csn cdif wcel wa c1 cc0 wph vx cv cc cC csn cdif wcel wa
      1cnd wph vx cv cc cC csn cdif wcel wa 0cnd subcld wph cL cc wcel vx cv
      cc cC csn cdif wcel rmmbkr.2 adantr mulcld subcld wph vx cv cc cC csn
      cdif wcel wa vx cv cC cmin co wph vx cv cc cC csn cdif wcel wa vx cv cC
      wph vx cv cc cC csn cdif wcel wa vx cv cc wcel vx cv cC wne wph vx cv cc
      cC csn cdif wcel wa vx cv cc cC csn cdif wcel vx cv cc wcel vx cv cC wne
      wa wph vx cv cc cC csn cdif wcel simpr vx cv cc cC eldifsn sylib simpld
      wph cC cc wcel vx cv cc cC csn cdif wcel rmmbkr.1 adantr subcld sqcld
      wph vx cv cc cC csn cdif wcel wa vx cv cC cmin co c2 cexp co cc0 wne vx
      cv cC cmin co cc0 wne wph vx cv cc cC csn cdif wcel wa vx cv cC wph vx
      cv cc cC csn cdif wcel wa vx cv cc wcel vx cv cC wne wph vx cv cc cC csn
      cdif wcel wa vx cv cc cC csn cdif wcel vx cv cc wcel vx cv cC wne wa wph
      vx cv cc cC csn cdif wcel simpr vx cv cc cC eldifsn sylib simpld wph cC
      cc wcel vx cv cc cC csn cdif wcel rmmbkr.1 adantr wph vx cv cc cC csn
      cdif wcel wa vx cv cc wcel vx cv cC wne wph vx cv cc cC csn cdif wcel wa
      vx cv cc cC csn cdif wcel vx cv cc wcel vx cv cC wne wa wph vx cv cc cC
      csn cdif wcel simpr vx cv cc cC eldifsn sylib simprd subne0d wph vx cv
      cc cC csn cdif wcel wa vx cv cC cmin co cc wcel vx cv cC cmin co c2 cexp
      co cc0 wne vx cv cC cmin co cc0 wne wb wph vx cv cc cC csn cdif wcel wa
      vx cv cC wph vx cv cc cC csn cdif wcel wa vx cv cc wcel vx cv cC wne wph
      vx cv cc cC csn cdif wcel wa vx cv cc cC csn cdif wcel vx cv cc wcel vx
      cv cC wne wa wph vx cv cc cC csn cdif wcel simpr vx cv cc cC eldifsn
      sylib simpld wph cC cc wcel vx cv cc cC csn cdif wcel rmmbkr.1 adantr
      subcld vx cv cC cmin co sqne0 syl mpbird divcld dmmptd eqtrd sseqtrrid
      $.
  $( The inverse map is holomorphic away from zero. $)
  rmmbjh $p |- ( ph -> ( CC \ { 0 } ) C_ dom ( CC _D ( y e. ( CC \ { 0 } ) |->
    ( C + ( L / y ) ) ) ) ) $=
    wph cc cc0 csn cdif cc cc0 csn cdif cc vy cc cc0 csn cdif cC cL vy cv cdiv
      co caddc co cmpt cdv co cdm cc cc0 csn cdif ssid wph cc vy cc cc0 csn
      cdif cC cL vy cv cdiv co caddc co cmpt cdv co cdm vy cc cc0 csn cdif cc0
      cL vy cv c2 cexp co cdiv co cneg caddc co cmpt cdm cc cc0 csn cdif wph
      cc vy cc cc0 csn cdif cC cL vy cv cdiv co caddc co cmpt cdv co vy cc cc0
      csn cdif cc0 cL vy cv c2 cexp co cdiv co cneg caddc co cmpt wph vy cC
      cc0 cL vy cv cdiv co cL vy cv c2 cexp co cdiv co cneg cc cc cc cc cc0
      csn cdif cc cr cc cpr wcel wph cnelprrecn a1i wph cC cc wcel vy cv cc
      cc0 csn cdif wcel rmmbkr.1 adantr wph vy cv cc cc0 csn cdif wcel wa 0cnd
      wph vy cc cc0 csn cdif cC cc cc cr cc cpr wcel wph cnelprrecn a1i wph cc
      cc0 csn cdif ccnfld ctopn cfv ccnfld ctopn cfv cc crest co cc cc0 csn
      cdif ccnfld ctopn cfv wcel wph cnn0opn a1i ccnfld ctopn cfv ctop wcel
      ccnfld ctopn cfv cc crest co ccnfld ctopn cfv wceq ccnfld ctopn cfv
      ccnfld ctopn cfv eqid cnfldtop ccnfld ctopn cfv ctop cc unicntop restid
      ax-mp eleqtrrdi rmmbkr.1 dvmptconst wph vy cv cc cc0 csn cdif wcel wa cL
      vy cv wph cL cc wcel vy cv cc cc0 csn cdif wcel rmmbkr.2 adantr wph vy
      cv cc cc0 csn cdif wcel wa vy cv cc wcel vy cv cc0 wne wph vy cv cc cc0
      csn cdif wcel wa vy cv cc cc0 csn cdif wcel vy cv cc wcel vy cv cc0 wne
      wa wph vy cv cc cc0 csn cdif wcel simpr vy cv cc cc0 eldifsn sylib
      simpld wph vy cv cc cc0 csn cdif wcel wa vy cv cc wcel vy cv cc0 wne wph
      vy cv cc cc0 csn cdif wcel wa vy cv cc cc0 csn cdif wcel vy cv cc wcel
      vy cv cc0 wne wa wph vy cv cc cc0 csn cdif wcel simpr vy cv cc cc0
      eldifsn sylib simprd divcld wph vy cv cc cc0 csn cdif wcel wa cL vy cv
      c2 cexp co cdiv co wph vy cv cc cc0 csn cdif wcel wa cL vy cv c2 cexp co
      wph cL cc wcel vy cv cc cc0 csn cdif wcel rmmbkr.2 adantr wph vy cv cc
      cc0 csn cdif wcel wa vy cv wph vy cv cc cc0 csn cdif wcel wa vy cv cc
      wcel vy cv cc0 wne wph vy cv cc cc0 csn cdif wcel wa vy cv cc cc0 csn
      cdif wcel vy cv cc wcel vy cv cc0 wne wa wph vy cv cc cc0 csn cdif wcel
      simpr vy cv cc cc0 eldifsn sylib simpld sqcld wph vy cv cc cc0 csn cdif
      wcel wa vy cv c2 cexp co cc0 wne vy cv cc0 wne wph vy cv cc cc0 csn cdif
      wcel wa vy cv cc wcel vy cv cc0 wne wph vy cv cc cc0 csn cdif wcel wa vy
      cv cc cc0 csn cdif wcel vy cv cc wcel vy cv cc0 wne wa wph vy cv cc cc0
      csn cdif wcel simpr vy cv cc cc0 eldifsn sylib simprd wph vy cv cc cc0
      csn cdif wcel wa vy cv cc wcel vy cv c2 cexp co cc0 wne vy cv cc0 wne wb
      wph vy cv cc cc0 csn cdif wcel wa vy cv cc wcel vy cv cc0 wne wph vy cv
      cc cc0 csn cdif wcel wa vy cv cc cc0 csn cdif wcel vy cv cc wcel vy cv
      cc0 wne wa wph vy cv cc cc0 csn cdif wcel simpr vy cv cc cc0 eldifsn
      sylib simpld vy cv sqne0 syl mpbird divcld negcld wph cL cc wcel cc vy
      cc cc0 csn cdif cL vy cv cdiv co cmpt cdv co vy cc cc0 csn cdif cL vy cv
      c2 cexp co cdiv co cneg cmpt wceq rmmbkr.2 vy cL dvrec syl dvmptadd
      dmeqd wph vy vy cc cc0 csn cdif cc0 cL vy cv c2 cexp co cdiv co cneg
      caddc co cmpt cc cc0 csn cdif cc0 cL vy cv c2 cexp co cdiv co cneg caddc
      co cc vy cc cc0 csn cdif cc0 cL vy cv c2 cexp co cdiv co cneg caddc co
      cmpt eqid wph vy cv cc cc0 csn cdif wcel wa cc0 cL vy cv c2 cexp co cdiv
      co cneg wph vy cv cc cc0 csn cdif wcel wa 0cnd wph vy cv cc cc0 csn cdif
      wcel wa cL vy cv c2 cexp co cdiv co wph vy cv cc cc0 csn cdif wcel wa cL
      vy cv c2 cexp co wph cL cc wcel vy cv cc cc0 csn cdif wcel rmmbkr.2
      adantr wph vy cv cc cc0 csn cdif wcel wa vy cv wph vy cv cc cc0 csn cdif
      wcel wa vy cv cc wcel vy cv cc0 wne wph vy cv cc cc0 csn cdif wcel wa vy
      cv cc cc0 csn cdif wcel vy cv cc wcel vy cv cc0 wne wa wph vy cv cc cc0
      csn cdif wcel simpr vy cv cc cc0 eldifsn sylib simpld sqcld wph vy cv cc
      cc0 csn cdif wcel wa vy cv c2 cexp co cc0 wne vy cv cc0 wne wph vy cv cc
      cc0 csn cdif wcel wa vy cv cc wcel vy cv cc0 wne wph vy cv cc cc0 csn
      cdif wcel wa vy cv cc cc0 csn cdif wcel vy cv cc wcel vy cv cc0 wne wa
      wph vy cv cc cc0 csn cdif wcel simpr vy cv cc cc0 eldifsn sylib simprd
      wph vy cv cc cc0 csn cdif wcel wa vy cv cc wcel vy cv c2 cexp co cc0 wne
      vy cv cc0 wne wb wph vy cv cc cc0 csn cdif wcel wa vy cv cc wcel vy cv
      cc0 wne wph vy cv cc cc0 csn cdif wcel wa vy cv cc cc0 csn cdif wcel vy
      cv cc wcel vy cv cc0 wne wa wph vy cv cc cc0 csn cdif wcel simpr vy cv
      cc cc0 eldifsn sylib simpld vy cv sqne0 syl mpbird divcld negcld addcld
      dmmptd eqtrd sseqtrrid $.
  $( A translated and scaled reciprocal is biholomorphic between the punctured
    planes. $)
  rmmbkbh $p |- ( ph -> ( ( x e. ( CC \ { C } ) |-> ( L / ( x - C ) ) ) : ( CC
    \ { C } ) -1-1-onto-> ( CC \ { 0 } ) /\ ( CC \ { C } ) C_ dom ( CC _D ( x
    e. ( CC \ { C } ) |-> ( L / ( x - C ) ) ) ) /\ ( CC \ { 0 } ) C_ dom ( CC
    _D `' ( x e. ( CC \ { C } ) |-> ( L / ( x - C ) ) ) ) ) ) $=
    wph cc cC csn cdif cc cc0 csn cdif vx cc cC csn cdif cL vx cv cC cmin co
      cdiv co cmpt wf1o cc cC csn cdif cc vx cc cC csn cdif cL vx cv cC cmin
      co cdiv co cmpt cdv co cdm wss cc cc0 csn cdif cc vx cc cC csn cdif cL
      vx cv cC cmin co cdiv co cmpt ccnv cdv co cdm wss wph cc cC csn cdif cc
      cc0 csn cdif vx cc cC csn cdif cL vx cv cC cmin co cdiv co cmpt vy cc
      cc0 csn cdif cC cL vy cv cdiv co caddc co cmpt wph vx cC cL rmmbkr.1
      rmmbkr.2 rmmbkr.3 rmmbkf wph vy cC cL rmmbkr.1 rmmbkr.2 rmmbkr.3 rmmbjf
      wph vx vy cC cL rmmbkr.1 rmmbkr.2 rmmbkr.3 rmmbjk wph vx vy cC cL
      rmmbkr.1 rmmbkr.2 rmmbkr.3 rmmbkj fcof1od wph vx cC cL rmmbkr.1 rmmbkr.2
      rmmbkr.3 rmmbkh wph cc cc0 csn cdif cc vy cc cc0 csn cdif cC cL vy cv
      cdiv co caddc co cmpt cdv co cdm cc vx cc cC csn cdif cL vx cv cC cmin
      co cdiv co cmpt ccnv cdv co cdm wph vy cC cL rmmbkr.1 rmmbkr.2 rmmbkr.3
      rmmbjh wph cc vx cc cC csn cdif cL vx cv cC cmin co cdiv co cmpt ccnv
      cdv co cc vy cc cc0 csn cdif cC cL vy cv cdiv co caddc co cmpt cdv co
      wph vx cc cC csn cdif cL vx cv cC cmin co cdiv co cmpt ccnv vy cc cc0
      csn cdif cC cL vy cv cdiv co caddc co cmpt cc cdv wph cc cC csn cdif cc
      cc0 csn cdif vx cc cC csn cdif cL vx cv cC cmin co cdiv co cmpt vy cc
      cc0 csn cdif cC cL vy cv cdiv co caddc co cmpt wph vx cC cL rmmbkr.1
      rmmbkr.2 rmmbkr.3 rmmbkf wph vy cC cL rmmbkr.1 rmmbkr.2 rmmbkr.3 rmmbjf
      wph vx vy cC cL rmmbkr.1 rmmbkr.2 rmmbkr.3 rmmbjk wph vx vy cC cL
      rmmbkr.1 rmmbkr.2 rmmbkr.3 rmmbkj 2fcoidinvd oveq2d dmeqd sseqtrrd 3jca
      $.
$}
