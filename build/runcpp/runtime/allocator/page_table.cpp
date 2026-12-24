#include "./page_table.h"

#include "./alloc.h"

namespace ᐸRuntimeᐳ
{
	PageTable::PageTable(): 
		root(nullptr), 
		last_insert_page(nullptr), last_contains_page(nullptr),
		last_insert_path(0), last_contains_path(0)
	{
		this->root = (void**)g_support_page_manager.allocate();
	}

	void PageTable::insertSlow(uintptr_t addr)
	{
		LevelIterator itr(addr, this->root);
		while(!itr.done()) {
			if(*itr.next == nullptr) {
				*itr.next = g_support_page_manager.allocate();
			}
			
			++itr;
		}

		this->last_insert_page = itr.itr;
		this->last_insert_path = addr >> GC_BITS_IN_ADDR_FOR_PAGE;

		*itr.next = (void*)1;
	}

	bool PageTable::containsSlow(uintptr_t addr)
	{
		LevelIterator itr(addr, this->root);
		while(!itr.done()) {
			if(*itr.next == nullptr) {
				return false;
			}
			
			++itr;
		}
		
		// although there is an early return path, we want to store the last
		// full path taken (down to the last page) as this is the most expensive
		this->last_contains_page = itr.itr;
		this->last_contains_path = addr >> GC_BITS_IN_ADDR_FOR_PAGE;

		return *itr.next == (void*)1;
	}
}
