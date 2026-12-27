#include <lean/lean.h>
#include <pari/pari.h>
#include <string.h>
#include <stdio.h>
#include "places.inc"

/* Called once per CLI request. The embedded GP source is fixed. No path,
   identifier, or arbitrary request text is evaluated. */
LEAN_EXPORT lean_obj_res face_places(b_lean_obj_arg data) {
    const char *args = lean_string_cstr(data);
    size_t n = strlen(args);
    if (strspn(args,"0123456789[], -") != n)
        return lean_mk_string("invalid integer-array payload");
    char *cmd = malloc(n+20);
    if (!cmd) return lean_mk_string("allocation failed");
    snprintf(cmd,n+20,"places(%s)",args);
    pari_init_opts(128000000,500000,INIT_DFTm);
    lean_object *volatile result = NULL;
    pari_CATCH(CATCH_ALL) {
        char *err = pari_err2str(pari_err_last());
        result=lean_mk_string(err);
    } pari_TRY {
        for (size_t j=0; program[j]; j++) gp_read_str(program[j]);
        char *s=GENtostr(gp_read_str(cmd));
        result=lean_mk_string(s);
        pari_free(s);
    } pari_ENDCATCH;
    free(cmd);
    pari_close();
    return result;
}
