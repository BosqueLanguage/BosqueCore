#include "./alloc.h"
#include "./memstats.h"

namespace ᐸRuntimeᐳ {
    MemStats g_memstats;
	thread_local AllocatorThreadLocalInfo tl_alloc_info;
	SupportPageManager g_support_page_manager;
    AllocatorGlobalInfo g_alloc_info;
}
