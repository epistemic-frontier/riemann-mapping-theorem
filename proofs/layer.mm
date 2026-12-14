${
  rmrtlpos.r $e |- ( ph -> L e. RR ) $.
  rmrtlpos.p $e |- ( ph -> 1 < L ) $.
  $( Positive radial threshold from the level of a scan. $)
  rmrtlpos $p |- ( ph -> ( 1 / ( 2 x. L ) ) e. RR+ ) $=
    wph c1 c2 cL cmul co c1 crp wcel wph 1rp a1i wph c2 cL c2 crp wcel wph 2rp
      a1i wph cL rmrtlpos.r wph cc0 c1 cL wph 0red wph 1red rmrtlpos.r cc0 c1
      clt wbr wph 0lt1 a1i rmrtlpos.p lttrd elrpd rpmulcld rpdivcld $.
${
  rmrtlloss.1 $e |- ( ph -> R e. RR ) $.
  rmrtlloss.2 $e |- ( ph -> 0 < R ) $.
  rmrtlloss.3 $e |- ( ph -> R < 1 ) $.
  rmrtlloss.g $e |- ( ph -> ( R ^ 2 ) <_ ( ( L - 1 ) / ( L + 1 ) ) ) $.
  $( Two opposite readings suffice for a logarithmic loss of at least one over
    eight times the squared level. $)
  rmrtlloss $p |- ( ph -> ( ( ( 1 / ( 2 x. L ) ) ^ 2 ) / 2 ) <_ -u ( log ` ( (
    2 x. ( sqrt ` R ) ) / ( 1 + R ) ) ) ) $=
    wph c1 c2 cL cmul co cdiv co cR rmrtlloss.1 rmrtlloss.2 rmrtlloss.3 wph cL
      rmrtlpos.r rmrtlpos.p rmrtlpos wph cR cL rmrtlloss.1 wph cc0 cR wph 0red
      rmrtlloss.1 rmrtlloss.2 ltled rmrtlloss.3 rmrtlpos.r rmrtlpos.p
      rmrtlloss.g rmscgap rmrtlossneg $.
$}

$}

${
  $d k D $.
  $d k F $.
  $d k L $.
  $d k ph $.
  rmrtlayer.f $e |- ( ph -> F : NN0 --> RR+ ) $.
  rmrtlayer.d $e |- ( ph -> D e. RR+ ) $.
  rmrtlayer.l $e |- ( ( ph /\ k e. NN0 ) -> D <_ ( F ` k ) ) $.
  rmrtlayer.r $e |- ( ph -> L e. RR ) $.
  rmrtlayer.p $e |- ( ph -> 1 < L ) $.
  rmrtlayer.x $e |- ( ( ( ph /\ k e. NN0 ) /\ -. ps ) -> R e. RR ) $.
  rmrtlayer.y $e |- ( ( ( ph /\ k e. NN0 ) /\ -. ps ) -> 0 < R ) $.
  rmrtlayer.z $e |- ( ( ( ph /\ k e. NN0 ) /\ -. ps ) -> R < 1 ) $.
  rmrtlayer.o $e |- ( ( ( ph /\ k e. NN0 ) /\ -. ps ) -> ( R ^ 2 ) <_ ( ( L -
    1 ) / ( L + 1 ) ) ) $.
  rmrtlayer.s $e |- ( ( ( ph /\ k e. NN0 ) /\ -. ps ) -> ( F ` ( k + 1 ) ) = (
    ( F ` k ) x. ( ( 2 x. ( sqrt ` R ) ) / ( 1 + R ) ) ) ) $.
  $( Explicit stopping index given the outer radius bound for failed scans. $)
  rmrtlayer $p |- ( ph -> E. k e. NN0 ( k <_ ( ( ( log ` ( F ` 0 ) ) - ( log `
    D ) ) / ( ( ( 1 / ( 2 x. L ) ) ^ 2 ) / 2 ) ) /\ ps ) ) $=
    wph wps c1 c2 cL cmul co cdiv co cD cR vk cF rmrtlayer.f wph cL
      rmrtlayer.r rmrtlayer.p rmrtlpos rmrtlayer.d rmrtlayer.l rmrtlayer.x
      rmrtlayer.y rmrtlayer.z wph vk cv cn0 wcel wa wps wn wa cR cL
      rmrtlayer.x wph vk cv cn0 wcel wa wps wn wa cc0 cR wph vk cv cn0 wcel wa
      wps wn wa 0red rmrtlayer.x rmrtlayer.y ltled rmrtlayer.z wph vk cv cn0
      wcel wa cL cr wcel wps wn wph cL cr wcel vk cv cn0 wcel rmrtlayer.r
      adantr adantr wph vk cv cn0 wcel wa c1 cL clt wbr wps wn wph c1 cL clt
      wbr vk cv cn0 wcel rmrtlayer.p adantr adantr rmrtlayer.o rmscgap
      rmrtlayer.s rmrtstop $.
$}

${
  $d k D $.
  $d k F $.
  $d k L $.
  $d k ph $.
  rmrtscan.f $e |- ( ph -> F : NN0 --> RR+ ) $.
  rmrtscan.d $e |- ( ph -> D e. RR+ ) $.
  rmrtscan.l $e |- ( ( ph /\ k e. NN0 ) -> D <_ ( F ` k ) ) $.
  rmrtscan.r $e |- ( ph -> L e. RR ) $.
  rmrtscan.p $e |- ( ph -> 1 < L ) $.
  rmrtscan.z $e |- ( ( ( ph /\ k e. NN0 ) /\ -. ps ) -> Z e. CC ) $.
  rmrtscan.n $e |- ( ( ( ph /\ k e. NN0 ) /\ -. ps ) -> Z =/= 0 ) $.
  rmrtscan.u $e |- ( ( ( ph /\ k e. NN0 ) /\ -. ps ) -> ( abs ` Z ) < 1 ) $.
  rmrtscan.v $e |- ( ( ( ph /\ k e. NN0 ) /\ -. ps ) -> U e. CC ) $.
  rmrtscan.a $e |- ( ( ( ph /\ k e. NN0 ) /\ -. ps ) -> ( abs ` U ) = 1 ) $.
  rmrtscan.b $e |- ( ( ( ph /\ k e. NN0 ) /\ -. ps ) -> ( ( ( abs ` ( U - Z )
    ) ^ 2 ) / ( 1 - ( ( abs ` Z ) ^ 2 ) ) ) <_ L ) $.
  rmrtscan.c $e |- ( ( ( ph /\ k e. NN0 ) /\ -. ps ) -> ( ( ( abs ` ( -u U - Z
    ) ) ^ 2 ) / ( 1 - ( ( abs ` Z ) ^ 2 ) ) ) <_ L ) $.
  rmrtscan.s $e |- ( ( ( ph /\ k e. NN0 ) /\ -. ps ) -> ( F ` ( k + 1 ) ) = (
    ( F ` k ) x. ( ( 2 x. ( sqrt ` ( abs ` Z ) ) ) / ( 1 + ( abs ` Z ) ) ) ) )
    $.
  $( Finite termination of a layer from two opposite Cayley readings at each
    omitted point and the derivative recurrence. The direction and the omitted
    point may vary with the step. $)
  rmrtscan $p |- ( ph -> E. k e. NN0 ( k <_ ( ( ( log ` ( F ` 0 ) ) - ( log `
    D ) ) / ( ( ( 1 / ( 2 x. L ) ) ^ 2 ) / 2 ) ) /\ ps ) ) $=
    wph wps cD cZ cabs cfv vk cF cL rmrtscan.f rmrtscan.d rmrtscan.l
      rmrtscan.r rmrtscan.p wph vk cv cn0 wcel wa wps wn wa cZ rmrtscan.z
      abscld wph vk cv cn0 wcel wa wps wn wa cZ cabs cfv wph vk cv cn0 wcel wa
      wps wn wa cZ rmrtscan.z rmrtscan.n absrpcld rpgt0d rmrtscan.u wph vk cv
      cn0 wcel wa wps wn wa cU cL cZ rmrtscan.z rmrtscan.v rmrtscan.a wph vk
      cv cn0 wcel wa cL cr wcel wps wn wph cL cr wcel vk cv cn0 wcel
      rmrtscan.r adantr adantr wph vk cv cn0 wcel wa c1 cL clt wbr wps wn wph
      c1 cL clt wbr vk cv cn0 wcel rmrtscan.p adantr adantr rmrtscan.u
      rmrtscan.b rmrtscan.c rmscouter rmrtscan.s rmrtlayer $.
$}
